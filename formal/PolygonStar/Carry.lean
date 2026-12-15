import PolygonStar.Stripes
open PlanarStar

/-! Transfer a packed sign computation to pointwise positivity
on the open positive quadrant. -/
open Finset
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 1800000

def weight (p : Site) (k : ℕ) : ℝ :=
  p.u^(k%1645)*p.t^(k/1645)

private lemma unpack {m : Mon} (p : Site) (h : m.deg ≤ (145,0,145)) :
    m.pack < slots ∧ m.atR p = m.s*weight p m.pack := by
  simp only [Mon.deg,Prod.mk_le_mk] at h
  have hx : m.pack % 1645 = m.x := by unfold Mon.pack; omega
  have hy : m.y = 0 := by omega
  have hz : m.pack / 1645 = m.z := by unfold Mon.pack; omega
  refine ⟨by unfold Mon.pack slots; omega, ?_⟩
  unfold Mon.atR weight
  rw [hx,hy,hz,pow_zero]
  ring

private lemma ordered_eval (p : Site) (hu : 0 < p.u) (ht : 0 < p.t)
    (f : ℕ → ℤ) (w : ℤ) (he : w = ∑ i ∈ range slots, f i*(radix:ℤ)^i)
    (hw : 0 < w) (hm : w.toNat &&& mask = 0)
    (hs : ∀ i < slots, (f i).natAbs < radix / 2) :
    0 < ∑ i ∈ range slots, (f i:ℝ)*weight p i := by
  have h := signs slots f w hs he hw.le (mask_eq ▸ hm)
  have hex : ∃ i ∈ range slots, 0 < f i := by
    by_contra! bad
    have : w = 0 := by
      rw [he]
      apply sum_eq_zero
      intro i hi
      rw [le_antisymm (bad _ hi) (h _ (mem_range.mp hi)), zero_mul]
    exact hw.ne' this
  have hweight (i : ℕ) : 0 < weight p i :=
    mul_pos (pow_pos hu _) (pow_pos ht _)
  apply sum_pos'
  · intro i hi
    have hi' := h i (mem_range.mp hi)
    exact mul_nonneg (by exact_mod_cast hi') (hweight i).le
  · obtain ⟨i,hi,hp⟩ := hex
    exact ⟨i,hi,mul_pos (Int.cast_pos.mpr hp) (hweight i)⟩

theorem transfer (p : Site) (hu : 0 < p.u) (ht : 0 < p.t)
    (hb : p.b = radix) (w : ℤ) (x : ℝ) (hw : 0 < w) (hm : w.toNat &&& mask = 0)
    (h : Expand p (2^510) (145,0,145) w x) : 0 < x := by
  classical
  obtain ⟨ι,_,v,hi,hv',hc,hw',hx'⟩ := h
  let f := fun i : ℕ => ∑ j, if (v j).pack=i then (v j).s else 0
  have hl (j : ι) := unpack p (hc j)
  have hsize (i : ℕ) : (f i).natAbs < radix / 2 := by
    have h' : |f i| ≤ (Fintype.card ι:ℤ) := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ : ι, (1:ℤ) := by
          apply sum_le_sum
          intro j _
          split
          · rw [← Int.natCast_natAbs,hv',Nat.cast_one]
          · simp
        _ = _ := by simp
    have hb' : 2^510 < radix/2 := by decide +kernel
    rw [← Int.natCast_natAbs] at h'
    omega
  have hi' : w = ∑ i ∈ range slots, f i*(radix:ℤ)^i := by
    rw [hw']
    simp only [f, sum_mul]
    rw [sum_comm (s:=range slots)]
    apply sum_congr rfl
    intro j _
    simp only [ite_mul, zero_mul, Mon.num, hb]
    rw [sum_ite_eq (range slots) (v j).pack, if_pos (mem_range.mpr (hl j).1)]
  have hr : x = ∑ i ∈ range slots, (f i:ℝ)*weight p i := by
    rw [hx']
    simp only [f, Int.cast_sum, sum_mul]
    rw [sum_comm (s:=range slots)]
    apply sum_congr rfl
    intro j _
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
    rw [sum_ite_eq (range slots) (v j).pack, if_pos (mem_range.mpr (hl j).1)]
    exact (hl j).2
  rw [hr]
  exact ordered_eval p hu ht f w hi' hw hm (fun i _ => hsize i)
end PolygonStar

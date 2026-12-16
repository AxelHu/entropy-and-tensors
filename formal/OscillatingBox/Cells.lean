import OscillatingBox.Shear
import OscillatingBox.Budget

/-! A thin input column costs one horizontal cell; its image has at most (n+4) times the peak factor in height. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma locate {x δ : ℝ} {k : ℕ} (hk : 0 < k) (hd : 0 < δ)
    (hx : 0 ≤ x) (hx' : x ≤ k*δ) :
    ∃ l : Fin k, 0 ≤ x - (l.val:ℝ)*δ ∧ x - (l.val:ℝ)*δ ≤ δ := by
  let i := ⌊x/δ⌋₊
  have hu : (i:ℝ) * δ ≤ x := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le))
  have hl : x < (i+1:ℝ) * δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  by_cases h : i < k
  · exact ⟨⟨i,h⟩,sub_nonneg.mpr hu,by simp only;linarith⟩
  · let l : Fin k := ⟨k-1,by omega⟩
    have ht : (l.val:ℝ)+1 = k := by exact_mod_cast (show l.val + 1 = k by dsimp [l]; omega)
    have hi : (l.val:ℝ) ≤ i := by exact_mod_cast (show l.val ≤ i by omega)
    refine ⟨l,sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hi hd.le).trans hu),?_⟩
    rw [← ht] at hx'
    linarith

lemma narrow (n a : ℕ) {u : ℝ} (hu : u ≤ s (n-a)) : s a * u ≤ s n := by
  refine (mul_le_mul_of_nonneg_left hu (s_nonneg _)).trans ?_
  rw [←s_add]
  exact s_anti (by omega)

lemma vertical {n : ℕ} {w : Pattern} (hw : good n w)
    {u y e : ℝ} (hu : 0 ≤ u) (hu' : u ≤ s (n-a w))
    (hy : y ≤ 2) (he : e ≤ s n) :
    shear w * u + s (b w) * y + e ≤ ((n:ℝ)+4) * 2^(M w) * s n := by
  have ht : s (M w) * (shear w * u) ≤ n * s n := by
    rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_right (shear_bound w) hu).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hw.2.2) (narrow _ _ hu')
      (mul_nonneg (s_nonneg _) hu) (Nat.cast_nonneg _)
  have hb : s (M w) * (s (b w) * y) ≤ 2*s n := by
    rw [←mul_assoc,←s_add,Nat.add_comm,b_plus_M]
    calc
      _ ≤ s (D w) * 2 := mul_le_mul_of_nonneg_left hy (s_nonneg _)
      _ ≤ s n * 2 := mul_le_mul_of_nonneg_right (s_anti hw.1) (by norm_num)
      _ = _ := mul_comm _ _
  have he' : s (M w) * e ≤ s n :=
    (mul_le_mul_of_nonneg_left he (s_nonneg _)).trans
      (mul_le_of_le_one_left (s_nonneg _) (s_le_one _))
  apply le_of_mul_le_mul_left _ (s_pos (M w))
  calc
    _ ≤ ((n:ℝ)+4) * s n := by linarith [s_pos n]
    _ = _ := by linear_combination -((n:ℝ)+4) * s n * s_mul (M w)

def tile (n : ℕ) (w : Pattern) (P : Plane) : Set Plane :=
  {z | ∃ x ∈ box, ∃ e ∈ Set.Icc (0:ℝ) (s n),
    z = (P.1 + s (a w) * x.1, P.2 + shear w * x.1 + s (b w) * x.2 + e)}

def tiles (n : ℕ) (w : Pattern) : ℕ := 2^(n-a w) * ((n+4)*2^(M w))

lemma tile_cover {n : ℕ} {w : Pattern} (hw : good n w) (P : Plane) :
    Budget n (tiles n w) (tile n w P) := by
  let I := Fin (2^(n-a w)) × Fin ((n+4)*2^(M w))
  let f : I → Plane := fun k =>
    let u := (k.1.val:ℝ) * s (n-a w)
    (P.1+s (a w)*u,P.2+shear w*u + k.2.val*s n)
  have hi : Fintype.card I = tiles n w := by simp [I,tiles]
  rw [←hi]
  apply Budget.labels f
  rintro _ ⟨x,hx,e,he,rfl⟩
  obtain ⟨l,hl,hl'⟩ := locate (Nat.two_pow_pos (n-a w)) (s_pos _) hx.1.1
    (hx.1.2.trans_eq (nat_mul_s _).symm)
  let u := x.1 - l.val * s (n-a w)
  have hv : 0 ≤ shear w * u + s (b w) * x.2 + e :=
    add_nonneg (add_nonneg (mul_nonneg (shear_nonneg _) hl)
      (mul_nonneg (s_nonneg _) hx.2.1)) he.1
  have hy : shear w * u + s (b w) * x.2 + e ≤ (((n+4)*2^(M w):ℕ):ℝ)*s n := by
    push_cast; exact vertical hw hl hl' hx.2.2 he.2
  obtain ⟨j,hj,hj'⟩ := locate (by positivity) (s_pos _) hv hy
  refine ⟨(l,j),?_⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  simp only [f]
  have hh := narrow n (a w) hl'
  have hh' := mul_nonneg (s_nonneg (a w)) hl
  dsimp [u] at hj hj'
  constructor <;> constructor <;> linarith [s_pos n]

end OscillatingBox

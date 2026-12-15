import PricedCover.Average

/-! Finite no-rounding conversion, by dropping a weighted potential
at least as fast as live vertices consume their budgets. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] [Fintype V]

def mass (r : I → ℕ) (a : I → V → ℕ) := ∑ i, r i * ∑ v, a i v

def active (a : I → V → ℕ) (i : I) := ∑ v, mark (a i v)

lemma drop_cost (r : I → ℕ) (a : I → V → ℕ) (s : Finset I) :
    mass r (residual a s) + (∑ i ∈ s, r i * active a i) = mass r a := by
  have e : (∑ i ∈ s, r i * active a i) =
      ∑ i, if i ∈ s then r i * active a i else 0 := by
    rw [←sum_filter];simp
  unfold mass
  rw [e,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ s
  · rw [if_pos h,←mul_add,active,←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro v _
    simp only [residual,if_pos h,Nat.sub_add_cancel (mark_le _)]
  simp [h,residual]

omit [DecidableEq I] in
lemma add_cost (r : I → ℕ) (a b : I → V → ℕ) :
    mass r (liftRound a b) = mass r b + ∑ i, r i * active a i := by
  simp only [mass,liftRound,active,sum_add_distrib,mul_add]

omit [DecidableEq I] in
lemma has_active (a : I → V → ℕ) (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (live : ¬∀ i v, a i v = 0) : 0 < ∑ i, w i * active a i := by
  push Not at live
  obtain ⟨i,v,h⟩ := live
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun i => w i * active a i)
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  apply Nat.mul_pos (hw i)
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun v => mark (a i v))
    (fun _ _ => Nat.zero_le _) (mem_univ v))
  simp [mark,h]

variable {J : Type} [Fintype J] [Nonempty J]

theorem integral_conversion {F : Family I} (valid : Valid F) (hF : Extends F)
    (draw : J → Finset I) (inF : ∀ j, draw j ∈ F)
    (r w : I → ℕ) (hw : ∀ i, 0 < w i) {D : ℕ} (hD : 0 < D)
    (ok : ∀ i, Fintype.card J * (D * w i) ≤ hits draw i * r i) (a : I → V → ℕ) :
    ∃ b, Covers F (Prices a) b ∧ (∀ i v, a i v = 0 → b i v = 0) ∧
      D * mass w b ≤ mass r a := by
  induction a using WellFounded.induction (measure (mass (V:=V) r)).wf with
  | h a ih =>
    by_cases z : ∀ i v, a i v = 0
    · refine ⟨fun _ _ => 0,fun e => ?_,fun _ _ _ => rfl,?_⟩
      · simp [Prices,z]
      simp [mass]
    obtain ⟨j,hj⟩ := average_round draw w r (active a) ok
    have nz := lt_of_lt_of_le (Nat.mul_pos hD (has_active a w hw z)) hj
    have eq := drop_cost r a (draw j)
    have drop : mass r (residual a (draw j)) < mass r a := by omega
    obtain ⟨b,hb,off,le⟩ := ih (residual a (draw j)) drop
    refine ⟨_,lift_round F valid hF a b (draw j) (inF j) off hb,?_,?_⟩
    · intro i v h
      have e := off i v (by simp [residual,h])
      simp [liftRound,h,e,mark]
    rw [add_cost,mul_add]
    omega

end
end PricedCover

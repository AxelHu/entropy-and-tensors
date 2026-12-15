import ValuedHulls.Tails

/-! A dimension-independent quadratic exponent in the non-Archimedean second selection lemma. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E D K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype D] (ν : Valuation K Γ) (v : E → D → K) (X : Finset E) (F : Finset (Finset E))

namespace Pivot

lemma selection (hd : 0 < Fintype.card D) (hn : 2 ≤ #X)
    (hf : F ⊆ X.powersetCard (Fintype.card D + 1)) :
    ∃ z ∈ X, #F ^ 2 ≤ 2 * Fintype.card D * (#X).choose (Fintype.card D + 1) *
      #(F.filter fun S => Lin ν (lift v) S z) := by
  let w := fun S => #(support ν (lift v) X S)
  let d := Fintype.card D
  let N := (#X).choose (d+1)
  let g := fun z => #(F.filter fun S => Lin ν (lift v) S z)
  have hx : 0 < #X := by omega
  obtain ⟨z,hz,hm⟩ := exists_max_image X g (card_pos.mp hx)
  have hsum : ∑ S ∈ F, w S ≤ #X * g z := by
    have h := sum_le_sum hm
    rw [sum_const,smul_eq_mul] at h
    exact le_trans (le_of_eq (incidence F X (Lin ν (lift v)))) h
  have hb : #X * (#F ^ 2) ≤ #X * (2 * d * N * g z) := by
    apply (Nat.mul_le_mul_left #X (pairs F w)).trans
    rw [mul_left_comm #X 2,mul_sum]
    have hl (S) (_ : S ∈ F) : #X * #(F.filter fun T => w T ≤ w S) ≤ w S * d * N :=
      small ν v X F hd hn hf _ (card_filter_le _ _)
    apply (Nat.mul_le_mul_left 2 (sum_le_sum hl)).trans
    rw [← sum_mul,← sum_mul]
    apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N (Nat.mul_le_mul_right d hsum))).trans
    exact le_of_eq (by ring)
  exact ⟨z,hz,Nat.le_of_mul_le_mul_left hb hx⟩

omit [Fintype D] in
lemma lin_lift (S : Finset E) (z : E) :
    Lin ν (lift v) S z ↔ InHull ν v S (v z) := by
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨t,ht,by simpa [lift] using he none,fun i => he (some i)⟩
  rintro ⟨t,ht,he,h⟩
  refine ⟨t,ht,?_⟩
  rintro (_|i)
  · simpa [lift] using he
  exact h i

end Pivot

theorem second_selection (hd : 0 < Fintype.card D) (hn : 2 ≤ #X)
    (hf : F ⊆ X.powersetCard (Fintype.card D + 1)) :
    ∃ z ∈ X, #F ^ 2 ≤ 2 * Fintype.card D * (#X).choose (Fintype.card D + 1) *
      #(F.filter fun S => InHull ν v S (v z)) := by
  simpa only [Pivot.lin_lift] using Pivot.selection ν v X F hd hn hf

#print axioms second_selection

end ValuedHulls

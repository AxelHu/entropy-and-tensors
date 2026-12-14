import BlockDescent.Column

/-! Maximality forces a weighted Hall inequality for every coset span. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


variable {n : ℕ} {φ : Pencil H X Y C} {S : Submodule ℤ X} {T : Submodule ℤ Y}

lemma compare {l s t u m r : ℕ} (hs : 0 < s) (hu : 0 < u) (h₁ : l = s * m)
    (h₂ : t ≤ u * r) (h₃ : l ^ p * u ^ q ≤ s ^ p * t ^ q) :
    m ^ p ≤ r ^ q := by
  subst l
  have h := h₃.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ q))
  rw [mul_pow,mul_pow,mul_assoc, mul_comm (u^q)] at h
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left h (by positivity))
    (by positivity)

variable [Finite X] [Finite Y] [Finite C] [IsAddCyclic C]

theorem expansion (bestST : Best φ p q S T) (x : Fin n → X) :
    Nat.card (span ℤ (Set.range (fun i => S.mkQ (x i)))) ^ p ≤
    Nat.card (column φ T x).range ^ q := by
  let M := (column φ T x).range
  have h := bestST.max _ _ (extend bestST.zero x)
  rw [card_emb] at h
  rw [←grow_map S x]
  exact compare Nat.card_pos Nat.card_pos (card_cut (show S ≤ grow S x from le_sup_left))
    (readout_bound M) h

end
end BlockDescent

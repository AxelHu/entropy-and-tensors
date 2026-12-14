import LocalTriple.Factors
import LocalTriple.Lift
import ClassThree.Score

/-! # The local positive-density test for Ingleton -/
namespace LocalTriple
open Subgroup ClassThree
variable {G : Type*} [Group G] [Finite G] (A B C D : Subgroup G)

theorem ingleton_of_dense (h : Dense A (A ⊓ B) (A ⊓ C) (A ⊓ D)) : Ing A B C D := by
  unfold Dense at h
  unfold Ing
  have h₁ := Nat.mul_le_mul_right (Nat.card (B ⊓ D : Subgroup G))
    (Nat.mul_le_mul_right (Nat.card (B ⊓ C : Subgroup G)) h)
  have h₂ := Nat.mul_le_mul_left (Nat.card A) (lift A B C D)
  have h₃ := Nat.mul_le_mul_left (Nat.card A)
    (Nat.mul_le_mul_right (Nat.card (A ⊓ B ⊓ D : Subgroup G))
      (Nat.mul_le_mul_right (Nat.card (A ⊓ B ⊓ C : Subgroup G)) (upper B C D)))
  simp only [mul_assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

theorem ingleton_of_pair
    (h : Factors (A ⊓ C) (A ⊓ D) ∨ Factors (A ⊓ B) (A ⊓ C) ∨
      Factors (A ⊓ B) (A ⊓ D)) : Ing A B C D :=
  ingleton_of_dense A B C D (dense_of_pair inf_le_left inf_le_left inf_le_left h)

theorem abelian_first (h : ∀ a ∈ A, ∀ b ∈ A, a*b = b*a) : Ing A B C D :=
  ingleton_of_pair A B C D (.inl (factors_of_abelian inf_le_left inf_le_left h))

theorem abelian_second (h : ∀ a ∈ B, ∀ b ∈ B, a*b = b*a) : Ing A B C D := by
  rw [ing_iff,← swap₁]
  exact (ing_iff _ _ _ _).mp (abelian_first B A C D h)

end LocalTriple

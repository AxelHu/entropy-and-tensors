import BlockDescent.Product
import BlockDescent.Reach

/-! The entropy of an image through a subgroup and the quotient. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {n k p q : ℕ}

lemma mass_block (S : Submodule ℤ A) (n : ℕ) : Nat.card (block S n) = Nat.card S ^ n := by
  let e : block S n ≃ (Fin n → S) := {
    toFun x i := ⟨x.val i,(block_iff x.val).mp x.property i⟩
    invFun y := ⟨fun i => (y i).val,(block_iff _).mpr (fun i => (y i).property)⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e,Nat.card_fun,Nat.card_fin]

lemma mass_quot [Finite A] (S : Submodule ℤ A) (n : ℕ) :
    Nat.card ((Fin n → A) ⧸ block S n) = Nat.card (A ⧸ S) ^ n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=block S n))
  rw [←(block S n).card_eq_card_quotient_mul_card,Nat.card_fun,Nat.card_fin,
    mass_block,←mul_pow,←S.card_eq_card_quotient_mul_card]

variable [Finite A] [Finite C]

omit [Finite C] in
lemma mass_kernel (f : A →ₗ[ℤ] C) (S : Submodule ℤ A) :
    Nat.card f.ker * Nat.card f.range =
    Nat.card (A ⧸ S) * Nat.card ((f.ker ⊓ S : Submodule ℤ A)) * Nat.card (S.map f) := by
  have e := card_linear (f.domRestrict S)
  erw [LinearMap.ker_domRestrict S f,LinearMap.range_domRestrict S f,
    ←card_emb,S.map_comap_subtype] at e
  rw [←card_linear,S.card_eq_card_quotient_mul_card,mul_comm (Nat.card S),e,←mul_assoc,inf_comm]

lemma monotone_card {X : Type*} [AddCommGroup X] [Finite X] {S T : Submodule ℤ X}
    (h : S ≤ T) : Nat.card S ≤ Nat.card T :=
  Nat.card_le_card_of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

lemma mass_le (f : A →ₗ[ℤ] C) (S : Submodule ℤ A) (M : Submodule ℤ C)
    (h : S.map f ≤ M) :
    Nat.card f.range ≤ Nat.card (A ⧸ S) * Nat.card M := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=f.ker))
  rw [mass_kernel f S,mul_left_comm (Nat.card f.ker),mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (monotone_card inf_le_left)
    (monotone_card h))

omit [Finite C] in
lemma mass_eq (f : A →ₗ[ℤ] C) (S : Submodule ℤ A) (M : Submodule ℤ C)
    (kS : f.ker ≤ S) (h : S.map f = M) :
    Nat.card f.range = Nat.card (A ⧸ S) * Nat.card M := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=f.ker))
  rw [mass_kernel f S,h,inf_eq_left.mpr kS,mul_assoc,mul_left_comm]

end
end BlockDescent

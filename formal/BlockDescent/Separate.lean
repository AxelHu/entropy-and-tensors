import BlockDescent.Product
import BlockDescent.Contract

/-! The finite cyclic target of order |C| separates cosets in every power of C. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {n k p q : ℕ}

abbrev Cash (C : Type*) := Coin (Nat.card C)
abbrev Account (C : Type*) [AddCommGroup C] := C →ₗ[ℤ] Cash C

def paired (F : Probe H A C) : Pencil H A (Account C) (Cash C) where
  toFun h := (LinearMap.id : Account C →ₗ[ℤ] C →ₗ[ℤ] Cash C).flip.comp (F h)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma paired_val (F : Probe H A C) (h : H) (a : A) (b : Account C) :
    paired F h a b = b (F h a) := rfl

def probe_at (f : (Fin k → C) →ₗ[ℤ] Cash C) (j : Fin k) : Account C :=
  f.comp (LinearMap.single ℤ (fun _ => C) j)

lemma eval_sum (f : (Fin k → C) →ₗ[ℤ] Cash C) (x : Fin k → C) :
    f x = ∑ j, probe_at f j (x j) := by
  calc
    f x = f (∑ j, Pi.single j (x j)) := by rw [Finset.univ_sum_single]
    _ = _ := map_sum f _ _

lemma separate_power [Finite C] (M : Submodule ℤ (Fin k → C)) (x : Fin k → C)
    (h : ∀ f : (Fin k → C) →ₗ[ℤ] Cash C, M ≤ f.ker → f x = 0) : x ∈ M := by
  apply (Submodule.Quotient.mk_eq_zero M).mp
  apply CharacterModule.eq_zero_of_character_apply
  intro χ
  let f : (Fin k → C) →ₗ[ℤ] Cash C := {
    toFun y := ⟨χ (M.mkQ y),point_mem Nat.card_pos (by
      rw [←map_nsmul,←map_nsmul,show Nat.card C • y = 0 by
         ext j; letI := Fintype.ofFinite C
         rw [Pi.smul_apply,Nat.card_eq_fintype_card,card_nsmul_eq_zero]
         rfl,map_zero,map_zero])⟩
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  refine congrArg Subtype.val (h f ?_)
  intro y hy
  apply Subtype.ext
  change χ (M.mkQ y) = 0
  rw [show M.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero M).mpr hy,map_zero]

end
end BlockDescent

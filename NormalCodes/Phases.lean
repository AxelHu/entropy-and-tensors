import NormalCodes.Paths
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Sitewise removal of characters

The target of a character over an algebraically closed field is a
divisible abelian group. Its injectivity (Baer's criterion) turns the
central embedding into a factorization by local characters. No assumption
on the characteristic is needed.
-/

namespace NormalCodes
open Subgroup
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]

@[implicit_reducible] private noncomputable def divisible (k : Type u) [Field k] [IsAlgClosed k] :
    DivisibleBy (Additive kˣ) ℕ := by
  apply divisibleByOfSMulRightSurj
  intro n hn y
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (y.toMul : k) (Nat.pos_of_ne_zero hn)
  have hnz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hz
    exact y.toMul.ne_zero hz.symm
  refine ⟨Additive.ofMul (Units.mk0 z hnz),?_⟩
  change (Units.mk0 z hnz) ^ n = y.toMul
  apply Units.ext
  exact (Units.val_pow_eq_pow_val _ _).trans hz

theorem extend_character {A B : Type u} [CommGroup A] [CommGroup B] (ι : A →* B)
    (hi : Function.Injective ι) (χ : A →* kˣ) :
    ∃ ψ : B →* kˣ, ∀ a, ψ (ι a) = χ a := by
  letI := divisible k
  letI := AddGroup.divisibleByIntOfDivisibleByNat (Additive kˣ)
  haveI := (Module.Baer.of_divisible (Additive kˣ)).injective
  obtain ⟨ψ,hψ⟩ := Module.Injective.out (MonoidHom.toAdditive ι).toIntLinearMap hi
    (MonoidHom.toAdditive χ).toIntLinearMap
  exact ⟨MonoidHom.toAdditive.symm ψ.toAddMonoidHom,fun a => hψ a⟩

omit [IsAlgClosed k] in
theorem factor_character {J : Type u} [Fintype J] {A : J → Type u} [∀ j, CommGroup (A j)]
    (ψ : (∀ j, A j) →* kˣ) :
    ∃ φ : ∀ j, A j →* kˣ, ∀ x, ψ x = ∏ j, φ j (x j) := by
  classical
  refine ⟨fun j => ψ.comp (MonoidHom.mulSingle A j),fun x => ?_⟩
  simp only [MonoidHom.comp_apply, ← map_prod]
  congr 1
  funext j
  rw [Fintype.prod_apply, Finset.prod_eq_single j]
  · exact (Pi.mulSingle_eq_same j (x j)).symm
  · intro i _ h
    exact Pi.mulSingle_eq_of_ne (Ne.symm h) _
  · simp

variable {Q J : Type u} [Group Q] [Fintype J] {B : J → Type u} [∀ j, Group (B j)]
variable {f : ∀ j, Q →* B j} (hf : Subdirect f)

/-- Each central phase splits into two endpoint factors and sitewise
factors. Each `walk` on the right is, recursively, a product of terms on
single edges. The same factorization works for paths of every length. -/
theorem Subdirect.phase (hf : Subdirect f) (s : Chart Q) (t : ∀ j, Chart (B j))
    (χ : center Q →* kˣ) :
    ∃ (η : Base Q → kˣ) (φ : ∀ j, center (B j) →* kˣ), ∀ u d,
      χ (s.walk u d) = η u *
        (∏ j, φ j ((t j).walk (hf.next j u) (d.map (f j)))) *
        (η (u * down d.prod))⁻¹ := by
  obtain ⟨ψ,hψ⟩ := extend_character hf.onCenter hf.center_injective χ
  obtain ⟨φ,hφ⟩ := factor_character ψ
  refine ⟨fun u => ψ (Subdirect.discrepancy f s t u),φ,fun u d => ?_⟩
  have h := congrArg ψ (hf.localize s t u d)
  rw [map_mul, hψ, map_mul, hφ (fun j =>
    (t j).walk (hf.next j u) (d.map (f j)))] at h
  exact eq_mul_inv_of_mul_eq h

end NormalCodes

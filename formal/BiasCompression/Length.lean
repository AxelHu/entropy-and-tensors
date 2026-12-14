import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Logarithmic sizes of submodules, also for non-free modules.
In particular the ring need not be a field, finite or local. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

def vol (X : Type*) := Real.log (Nat.card X : ℝ)

lemma pos (X : Type*) [Finite X] [Nonempty X] : 0 < (Nat.card X : ℝ) := by
  exact_mod_cast Nat.card_pos (α := X)

lemma vol_nonneg (X : Type*) [Finite X] [Nonempty X] : 0 ≤ vol X :=
  Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := X))

lemma vol_congr {X Y : Type*} (e : X ≃ Y) : vol X = vol Y := by
  rw [vol,vol,Nat.card_congr e]

@[simp] lemma vol_top : vol (⊤ : Submodule R M) = vol M :=
  vol_congr Submodule.topEquiv.toEquiv

@[simp] lemma vol_bot : vol (⊥ : Submodule R M) = 0 := by
  simp [vol]

lemma split (f : M →ₗ[R] N) [Finite M] :
    vol M = vol (LinearMap.ker f) + vol f.range := by
  haveI : Finite (M ⧸ f.ker) := Finite.of_surjective _ f.ker.mkQ_surjective
  haveI : Finite f.range := Finite.of_equiv _ f.quotKerEquivRange.toEquiv
  have h := (LinearMap.ker f).card_eq_card_quotient_mul_card
  rw [Nat.card_congr f.quotKerEquivRange.toEquiv] at h
  rw [vol,h,Nat.cast_mul,Real.log_mul (pos _).ne' (pos _).ne']; rfl

lemma restrict (f : M →ₗ[R] N) [Finite M] (U : Submodule R M) :
    vol U = vol (U ⊓ LinearMap.ker f : Submodule R M) + vol (U.map f) := by
  rw [split (f.domRestrict U), LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← map_comap_subtype]
  rw [← vol_congr (Submodule.equivMapOfInjective U.subtype U.subtype_injective _).toEquiv]

lemma mono [Finite M] {A B : Submodule R M} (h : A ≤ B) : vol A ≤ vol B := by
  apply Real.log_le_log (pos A)
  exact_mod_cast Nat.card_le_card_of_injective _ (Submodule.inclusion_injective h)

lemma onto_quotient [Finite M] (A B : Submodule R M) :
    vol (A ⊔ B : Submodule R M) = vol A + vol (B.map A.mkQ) := by
  have h : A.map A.mkQ = ⊥ := by
    apply bot_unique
    rw [Submodule.map_le_iff_le_comap,← LinearMap.ker,Submodule.ker_mkQ]
  rw [restrict A.mkQ (A ⊔ B),Submodule.ker_mkQ,inf_eq_right.mpr le_sup_left,
    Submodule.map_sup,h,bot_sup_eq]

lemma modulus [Finite M] (A B : Submodule R M) :
    vol (A ⊔ B : Submodule R M) + vol (A ⊓ B : Submodule R M) = vol A + vol B := by
  have h := restrict A.mkQ B
  rw [Submodule.ker_mkQ,inf_comm] at h
  rw [onto_quotient]; linarith

def rk (U : Submodule R M) (L : Submodule R N) (D : M →ₗ[R] N) :=
  vol (L ⊔ U.map D : Submodule R N) - vol L

lemma rk_ker [Finite M] [Finite N] (U : Submodule R M) (L : Submodule R N) (D : M →ₗ[R] N) :
    rk U L D = vol U - vol (U ⊓ L.comap D : Submodule R M) := by
  have h := restrict (L.mkQ.comp D) U
  rw [LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.map_comp] at h
  rw [rk,onto_quotient]; linarith

lemma rk_nonneg [Finite N] (U : Submodule R M) (L : Submodule R N) (D : M →ₗ[R] N) :
    0 ≤ rk U L D := sub_nonneg.mpr (mono le_sup_left)

end
end BiasCompression

import SimilarityDimension.Still

/-! Projection to an orthogonal representative; restriction of a preserving orthogonal map. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open Submodule
variable (V : Submodule ℝ E)

abbrev out := Vᗮ.orthogonalProjection

@[simp] lemma out_val (x : Vᗮ) : out V (x:E) = x :=
  orthogonalProjection_mem_subspace_eq_self x

lemma out_shadow (x : E) : (out V x:E) = shadow V x := rfl

lemma out_zero (x : E) : out V x = 0 ↔ x ∈ V := by
  rw [←zero_shadow]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

lemma out_le (x : E) : ‖out V x‖ ≤ ‖x‖ := shadow_bound _ _

variable (U : E ≃ₗᵢ[ℝ] E) (h : turn V U = V)

include h in
lemma stable_out (x : E) : (out V (U x):E) = U (out V x) := by
  rw [out_shadow,turn_shadow,h];rfl

def restricted (h : turn V U = V) : Vᗮ →ₗᵢ[ℝ] Vᗮ where
  toLinearMap := (out V).toLinearMap.comp (U.toLinearEquiv.toLinearMap.comp Vᗮ.subtype)
  norm_map' x := by
    change ‖(out V (U x):E)‖ = _
    rw [stable_out V U h,out_val,LinearIsometryEquiv.norm_map]
    rfl

def rotate (h : turn V U = V) : Vᗮ ≃ₗᵢ[ℝ] Vᗮ :=
  LinearIsometryEquiv.ofSurjective (restricted V U h)
    ((LinearMap.injective_iff_surjective (f:=(restricted V U h).toLinearMap)).mp
      (restricted V U h).injective)

lemma rotate_coe (z : Vᗮ) : (rotate V U h z:E) = U z := by
  change (out V (U z):E) = _
  rw [stable_out V U h,out_val]

lemma rotate_out (x : E) : rotate V U h (out V x) = out V (U x) :=
  Subtype.ext ((rotate_coe V U h _).trans (stable_out V U h _).symm)


end SimilarityDimension

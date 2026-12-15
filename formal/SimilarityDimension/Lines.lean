import SimilarityDimension.Saturation

/-! A line as the kernel of a moving hyperplane projection. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def line (v : E) := (ℝ ∙ v)

omit [FiniteDimensional ℝ E] in
lemma turn_line (v : E) (U : E ≃ₗᵢ[ℝ] E) : turn (line v) U = line (U.symm v) := by
  unfold line turn
  rw [comap_equiv_eq_map_symm]
  rw [Submodule.map_span,Set.image_singleton]
  rfl

def approxShadow (u x : E) := x - inner ℝ u x • u

omit [FiniteDimensional ℝ E] in
lemma approx_continuous (x : E) : Continuous fun u => approxShadow u x := by
  unfold approxShadow
  fun_prop

lemma line_shadow {v : E} (hv : ‖v‖ = 1) (x : E) :
    shadow (line v) x = approxShadow v x := by
  rw [shadow,starProjection_orthogonal_val,line,starProjection_unit_singleton ℝ hv]
  rfl

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma line_nonzero {v : E} (hv : ‖v‖ = 1) : v ≠ 0 := by
  intro h
  simp [h] at hv

omit [FiniteDimensional ℝ E] in
lemma line_rank {v : E} (hv : ‖v‖ = 1) : finrank ℝ (line v) = 1 :=
  finrank_span_singleton (line_nonzero hv)

omit [FiniteDimensional ℝ E] in
lemma line_ne {v : E} (hv : ‖v‖ = 1) : line v ≠ ⊥ := by
  intro h
  have := line_rank hv
  rw [h,finrank_bot] at this
  contradiction

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0:E) 1

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma unit_norm (x : Sphere E) : ‖(x:E)‖ = 1 := by
  simp [Sphere]

end SimilarityDimension

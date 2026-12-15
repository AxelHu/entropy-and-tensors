import SimilaritySlices.SquareSlices

/-! Transfer a summable family of thinnings and eventual pointwise bounds to a full-mass slicing theorem. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]

open Real

theorem ae_fiber_core [Nonempty E] [SecondCountableTopology F]
    {μ : Measure E} [IsProbabilityMeasure μ]
    {φ : E → F} (hp : Continuous φ) {X : Set E} (hc : IsCompact X)
    (he : ∀ᵐ x ∂μ, x ∈ X) {b a d : ℝ} (hb : 0 < b) (ha : b < a) (hd : 0 < d)
    (ν : ℕ → Measure E) (hν : ∀ i, ν i ≤ μ)
    {f : ℕ → ℝ} (hf : Summable f) (hn : ∀ i, 0 ≤ f i)
    (hl : ∀ i, (μ - ν i) Set.univ ≤ ENNReal.ofReal (f i))
    (h : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ z : E, x ∈ ball z (exp (-(n^2*d))) →
      ∀ T : Set F, MeasurableSet T → ν n (ball z (exp (-(n^2*d))) ∩ φ ⁻¹' T) ≤
      ENNReal.ofReal (exp (-(n^2*(a*d)))) * μ (φ ⁻¹' T)) :
    ∀ᵐ x ∂μ, ENNReal.ofReal b ≤ dimH (X ∩ φ ⁻¹' {φ x}) := by
  refine ae_of_cores ν hν hf hn hl fun ξ hξ ht => ?_
  haveI := isFiniteMeasure_of_le μ hξ
  let S (i : ℕ) := {x : E | ∀ n : ℕ, i ≤ n → ∀ z : E, x ∈ ball z (exp (-(n^2*d))) →
    ∀ T : Set F, MeasurableSet T → ν n (ball z (exp (-(n^2*d))) ∩ φ ⁻¹' T) ≤
      ENNReal.ofReal (exp (-(n^2*(a*d)))) * μ (φ ⁻¹' T)}
  have hs : ∀ᵐ x ∂ξ, x ∈ ⋃ i, S i := by
    filter_upwards [h.filter_mono (ae_mono hξ)] with x hx
    exact Set.mem_iUnion.mpr (eventually_atTop.mp hx)
  rw [← Measure.restrict_eq_self_of_ae_mem hs, ae_restrict_iUnion_iff]
  intro i
  refine ae_fiber_sq (μ := μ) hp hc (ae_restrict_of_ae (he.filter_mono (ae_mono hξ))) hb ha hd ?_
  filter_upwards [ht,eventually_ge_atTop i] with n hle hi z T hT
  by_cases hx : ((ball z (exp (-(n^2*d))) ∩ φ ⁻¹' T) ∩ S i).Nonempty
  · obtain ⟨x,⟨hx,_⟩,hx'⟩ := hx
    exact ((Measure.restrict_apply_le _ _).trans (hle _)).trans (hx' n hi z hx T hT)
  · rw [Measure.restrict_apply (isOpen_ball.measurableSet.inter (hp.measurable hT)),
      Set.not_nonempty_iff_eq_empty.mp hx, measure_empty]
    exact bot_le

end SimilarityDimension

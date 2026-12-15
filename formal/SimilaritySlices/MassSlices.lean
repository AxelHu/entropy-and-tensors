import SimilaritySlices.LocalDom
import SimilaritySlices.CheapBalls

/-! Mass distribution on fibers of a continuous map, with no disintegration theorem. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]

theorem ae_fiber [Nonempty E] [SecondCountableTopology F]
    {μ η : Measure E} [IsProbabilityMeasure μ] [IsFiniteMeasure η]
    {π : E → F} (hp : Continuous π) {X : Set E} (hc : IsCompact X)
    (he : ∀ᵐ x ∂η, x ∈ X) {b R : ℝ} (hb : 0 < b) (hR : 0 < R)
    (h : ∀ z : E, ∀ r : ℝ, 0 < r → r ≤ R → ∀ T : Set F, MeasurableSet T →
      η (ball z r ∩ π ⁻¹' T) ≤ (ENNReal.ofReal r)^b * μ (π ⁻¹' T)) :
    ∀ᵐ x ∂η, ENNReal.ofReal b ≤ dimH (X ∩ π ⁻¹' {π x}) := by
  haveI : IsProbabilityMeasure (μ.map π) := Measure.isProbabilityMeasure_map hp.measurable.aemeasurable
  refine ae_of_ae_map (p := fun y => ENNReal.ofReal b ≤ dimH (X ∩ π ⁻¹' {y}))
    hp.measurable.aemeasurable (ae_local_small (μ := μ.map π) ?_)
  intro y hy ε hε
  obtain ⟨z,r,hs,hr,ht⟩ := cheap_balls hb hR (lt_of_not_ge hy) hε
  let O := ⋃ n, ball (z n) (r n)
  have ho : IsOpen O := isOpen_iUnion fun _ => isOpen_ball
  let U := (π '' (X \ O))ᶜ
  have hu : IsOpen U := ((hc.diff ho).image hp).isClosed.isOpen_compl
  have hym : y ∈ U := by
    rintro ⟨x,⟨hx,hx'⟩,hxy⟩
    exact hx' (hs ⟨hx,hxy⟩)
  refine ⟨U,hu,hym,fun T hT hU => ?_⟩
  rw [Measure.map_apply hp.measurable hT, Measure.map_apply hp.measurable hT]
  calc
    η (π ⁻¹' T) ≤ η (⋃ n, ball (z n) (r n) ∩ π ⁻¹' T) := by
      refine measure_mono_ae ?_
      filter_upwards [he] with x hx hxT
      have hxo : x ∈ O := by
        by_contra hn
        exact (hU hxT) ⟨x,⟨hx,hn⟩,rfl⟩
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hxo
      exact Set.mem_iUnion.mpr ⟨n,hn,hxT⟩
    _ ≤ ∑' n, η (ball (z n) (r n) ∩ π ⁻¹' T) := measure_iUnion_le _
    _ ≤ ∑' n, (ENNReal.ofReal (r n))^b * μ (π ⁻¹' T) :=
      ENNReal.tsum_le_tsum fun n => h _ _ (hr n).1 (hr n).2 T hT
    _ ≤ _ := by rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left ht _

end SimilarityDimension

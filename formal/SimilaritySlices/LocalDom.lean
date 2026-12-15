import SimilaritySlices.Cores
import SimilarityDimension.Dimensions

/-! Local smallness on pullbacks implies nullity without a measurable choice of exceptional fibers. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem ae_local_small [SecondCountableTopology E] {μ σ : Measure E} [IsProbabilityMeasure μ]
    [IsFiniteMeasure σ] {P : E → Prop}
    (h : ∀ y, ¬P y → ∀ ε : ℝ≥0∞, 0 < ε → ∃ U : Set E, IsOpen U ∧ y ∈ U ∧
      ∀ T : Set E, MeasurableSet T → T ⊆ U → σ T ≤ ε * μ T) :
    ∀ᵐ y ∂σ, P y := by
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  let τ := σ ⊓ ((ε : ℝ≥0∞) • μ)
  have ht : τ ≤ σ := inf_le_left
  haveI := isFiniteMeasure_of_le σ ht
  have hbad : {y | ¬P y} ⊆ (σ - τ).supportᶜ := by
    intro y hy hm
    obtain ⟨U,ho,hu,hle⟩ := h y hy ε (ENNReal.coe_pos.mpr hε)
    have hh : σ.restrict U ≤ τ := by
      refine le_inf Measure.restrict_le_self (Measure.le_iff.mpr fun T hT => ?_)
      rw [Measure.restrict_apply hT, Measure.smul_apply, smul_eq_mul]
      exact (hle _ (hT.inter ho.measurableSet) Set.inter_subset_right).trans
        (mul_le_mul_right (measure_mono Set.inter_subset_left) _)
    have hc := (Measure.mem_support_iff_forall y).mp hm U (ho.mem_nhds hu)
    rw [Measure.sub_apply ho.measurableSet ht] at hc
    have hl := hh U
    rw [Measure.restrict_apply ho.measurableSet, Set.inter_self] at hl
    exact (not_le.mpr hc) (tsub_eq_zero_of_le hl).le
  calc
    _ = (σ - τ + τ) {y | ¬P y} := by rw [Measure.sub_add_cancel_of_le ht]
    _ ≤ (σ - τ) (σ - τ).supportᶜ + ((ε : ℝ≥0∞) • μ) Set.univ := by
      rw [Measure.add_apply]
      exact add_le_add (measure_mono hbad)
        ((measure_mono (Set.subset_univ _)).trans
          ((show τ ≤ (ε : ℝ≥0∞) • μ from inf_le_right) _))
    _ = _ := by rw [Measure.measure_compl_support, zero_add, Measure.smul_apply,
      smul_eq_mul, measure_univ, mul_one]

end SimilarityDimension

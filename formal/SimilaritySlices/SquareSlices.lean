import SimilaritySlices.MassSlices

/-! Only a square sequence of logarithmic radii is needed in the fiber mass estimate. -/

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

theorem ae_fiber_sq [Nonempty E] [SecondCountableTopology F]
    {μ η : Measure E} [IsProbabilityMeasure μ] [IsFiniteMeasure η]
    {φ : E → F} (hp : Continuous φ) {X : Set E} (hc : IsCompact X)
    (he : ∀ᵐ x ∂η, x ∈ X) {b a d : ℝ} (hb : 0 < b) (ha : b < a) (hd : 0 < d)
    (h : ∀ᶠ n : ℕ in atTop, ∀ z : E, ∀ T : Set F, MeasurableSet T →
      η (ball z (exp (-(n^2*d))) ∩ φ ⁻¹' T) ≤
      ENNReal.ofReal (exp (-(n^2*(a*d)))) * μ (φ ⁻¹' T)) :
    ∀ᵐ x ∂η, ENNReal.ofReal b ≤ dimH (X ∩ φ ⁻¹' {φ x}) := by
  have he' := (tendsto_nat_floor_atTop.comp (log_mesh hd)).eventually h
  have hr' : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hu' : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 :=
    (gt_mem_nhds zero_lt_one : Set.Iio (1:ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds
  have H : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z : E, ∀ T : Set F, MeasurableSet T →
      η (ball z r ∩ φ ⁻¹' T) ≤ (ENNReal.ofReal r)^b * μ (φ ⁻¹' T) := by
    filter_upwards [he',hr',hu',(log_mesh hd).eventually (mesh_rates ha zero_lt_one hd),
      (log_mesh hd).eventually (mesh_scales zero_lt_one hd)] with r hn hr hr₁ hm hs z T hT
    rw [log_depth hd hr hr₁,neg_neg,exp_log hr] at hs
    rw [log_depth hd hr hr₁] at hm
    refine (measure_mono (μ:=η) (Set.inter_subset_inter_left (φ ⁻¹' T) (ball_subset_ball (x:=z) hs.2))).trans ?_
    refine (hn z T hT).trans (mul_le_mul_left ?_ _)
    rw [ENNReal.ofReal_rpow_of_nonneg hr.le hb.le, Real.rpow_def_of_pos hr]
    apply ENNReal.ofReal_le_ofReal
    rw [exp_le_exp]
    simp only [Function.comp_apply]
    linarith only [hm.1]
  obtain ⟨R,hR,hR'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp H
  exact ae_fiber (μ := μ) hp hc he hb hR (fun z _ hr hle => hR' ⟨hr,hle⟩ z)

end SimilarityDimension

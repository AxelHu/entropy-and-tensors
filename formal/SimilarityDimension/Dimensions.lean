import SimilarityDimension.UpperLocal
import DiagonalDimension.Hausdorff

/-! Passing from the finite rates to Euclidean local and Hausdorff dimension. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Metric MeasureTheory Filter Topology
variable [MeasurableSpace E] [BorelSpace E]

open Real

theorem bracket (he : D.dim ∈ D.Scores) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z ∂D.measure, ∀ᶠ r in 𝓝[>] (0:ℝ),
      D.dim - ε < localSlope D.measure z r ∧ localSlope D.measure z r < D.dim + ε := by
  obtain ⟨V,hv,he⟩ := he
  obtain ⟨d,hd,hu⟩ := D.upper_square V hv (b:=D.dim+ε/2) (by linarith)
  filter_upwards [hu,D.lower_square (a:=D.dim-ε/2) (by linarith) hd] with z hu' hl'
  exact interpolate D.measure z (by linarith) (by linarith) hd
    (by unfold stretch; positivity) (hl'.and hu')

theorem local_law (he : D.dim ∈ D.Scores) :
    ∀ᵐ z ∂D.measure, Tendsto (localSlope D.measure z) (𝓝[>] 0) (𝓝 D.dim) := by
  have h := ae_all_iff.mpr (fun k : ℕ => D.bracket he (ε:=1/((k:ℝ)+1)) (by positivity))
  filter_upwards [h] with z hz
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    filter_upwards [hz k] with r hr
    exact lt_trans (by linarith only [hk]) hr.1
  · obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
    filter_upwards [hz k] with r hr
    exact lt_trans hr.2 (by linarith only [hk])

/-- The same number is the invariant-space minimum, the almost-sure local
dimension, and the exact Hausdorff dimension of the probability law. -/
def Formula (ν : Measure E) : Prop :=
  IsLeast D.Scores D.dim ∧
  (∀ᵐ z ∂ν, Tendsto (localSlope ν z) (𝓝[>] 0) (𝓝 D.dim)) ∧
  (∀ T, ν T ≠ 0 → ENNReal.ofReal D.dim ≤ dimH T) ∧
  ∃ T, MeasurableSet T ∧ ν Tᶜ = 0 ∧ dimH T = ENNReal.ofReal D.dim

theorem formula_of_minimum (he : IsLeast D.Scores D.dim)
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : ν = Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • ν.map (D.letter a))) :
    D.Formula ν := by
  rw [D.unique hν]
  have hl := D.local_law he.1
  exact ⟨he,hl,hausdorff_of_local D.measure hl⟩

theorem slow_formula (hf : D.Full) (hs : D.Slow)
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : ν = Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • ν.map (D.letter a))) :
    D.Formula ν := D.formula_of_minimum (D.slow_minimum hf hs) hν


end SIFS

end SimilarityDimension

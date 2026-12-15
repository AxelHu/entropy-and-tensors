import SimilarityDimension.TestIntegral

/-! Solutions of the fixed-point equation coincide with the Bernoulli coding measure, with no auxiliary integrability assumption. -/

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
variable (f : BoundedContinuousFunction E ℝ) (x : E)


lemma act_limit (ω : ℕ → A) :
    Tendsto (fun n => D.F (initial n ω) x) atTop (𝓝 (D.code ω)) := by
  have he : Tendsto (fun n => D.L (initial n ω) • D.O (initial n ω) x) atTop (𝓝 (0:E)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => (Real.exp (-D.low))^n * ‖x‖) atTop (𝓝 0) by
        simpa using D.shrink_zero.mul_const ‖x‖)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (D.Lpos _),LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (D.shrink _) (norm_nonneg _)
  simpa only [F,add_zero] using (D.code_limit ω).add he

variable [MeasurableSpace E] [BorelSpace E]

lemma evolution_limit : Tendsto (fun n => D.evolution f n x) atTop
    (𝓝 (∫ y, f y ∂D.measure)) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let g (n : ℕ) (v : W A n) := f (D.F v x)
  have h₀ (n : ℕ) : D.evolution f n x = ∫ ω, g n (initial n ω) ∂DiagonalDimension.letters D.μ :=
    (initial_integral D.μ (g n)).symm
  have h₁ : (∫ y, f y ∂D.measure) = ∫ ω, f (D.code ω) ∂DiagonalDimension.letters D.μ :=
    integral_map D.code_meas.aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [h₀,h₁]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    (Eventually.of_forall fun ω => f.continuous.continuousAt.tendsto.comp (D.act_limit x ω))
  exact ((measurable_of_finite (g n)).comp (initial_meas n)).aestronglyMeasurable

theorem unique {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : ν = Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • ν.map (D.letter a))) :
    ν = D.measure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h := tendsto_integral_of_dominated_convergence (μ:=ν) (F:=D.evolution f)
    (f:=fun _ => ∫ y, f y ∂D.measure) (fun _ => ‖f‖)
    (fun n => (D.evolution_continuous f n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => D.evolution_bound f x n)
    (Eventually.of_forall fun y => D.evolution_limit f y)
  simp only [integral_evolution f hν,integral_const,probReal_univ,one_smul] at h
  exact tendsto_nhds_unique tendsto_const_nhds h


end SIFS

end SimilarityDimension

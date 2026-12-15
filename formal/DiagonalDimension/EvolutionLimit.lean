import DiagonalDimension.Evolution

/-! Every deterministic starting point converges in bounded continuous observables to the coding measure. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

lemma initial_integral [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Law A) (g : W A n → ℝ) :
    (∫ ω, g (initial n ω) ∂letters μ) = mean (words μ n) g := by
  let ρ := (letters μ).map (initial n)
  haveI : IsProbabilityMeasure ρ :=
    Measure.isProbabilityMeasure_map (initial_meas n).aemeasurable
  rw [←integral_map (initial_meas n).aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    integral_fintype (μ:=ρ) Integrable.of_finite]
  refine sum_congr rfl fun w _ => ?_
  have he : ρ.real {w} = (words μ n).p w := by
    rw [measureReal_def,Measure.map_apply (initial_meas n) (measurableSet_singleton _)]
    exact cylinder_law μ w
  rw [he,smul_eq_mul]

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]
variable (f : BoundedContinuousFunction (I → ℝ) ℝ) (x : I → ℝ)

lemma act_limit (ω : ℕ → A) :
    Tendsto (fun n => D.actWord (initial n ω) x) atTop (𝓝 (D.code ω)) := by
  have he : Tendsto (fun n => D.L (initial n ω)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => D.L_decay (initial n ω) i)
      (tendsto_pow_atTop_nhds_zero_of_lt_one D.shrink_pos.le D.shrink_lt)
  simpa only [zero_mul,add_zero] using (D.code_limit ω).add (he.mul_const x)

lemma evolution_limit : Tendsto (fun n => D.evolution f n x) atTop
    (𝓝 (∫ y, f y ∂D.selfAffine)) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let g (n : ℕ) (v : W A n) := f (D.actWord v x)
  have h₀ (n : ℕ) : D.evolution f n x = ∫ ω, g n (initial n ω) ∂letters D.μ :=
    (initial_integral D.μ (g n)).symm
  have h₁ : (∫ y, f y ∂D.selfAffine) = ∫ ω, f (D.code ω) ∂letters D.μ :=
    integral_map D.code_meas.aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [h₀,h₁]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    (Eventually.of_forall fun ω => f.continuous.continuousAt.tendsto.comp (D.act_limit x ω))
  exact ((measurable_of_finite (g n)).comp (initial_meas n)).aestronglyMeasurable

end DIFS

end DiagonalDimension

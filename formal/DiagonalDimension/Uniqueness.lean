import DiagonalDimension.InvariantIntegral
import DiagonalDimension.EvolutionLimit

/-! Identification with any solution of the probability fixed-point equation. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

/-- No support or moment condition on the fixed probability measure. -/
theorem unique {ν : Measure (I → ℝ)} [IsProbabilityMeasure ν]
    (hν : ν = Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • ν.map (D.act a))) :
    ν = D.selfAffine := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h := tendsto_integral_of_dominated_convergence (μ:=ν) (F:=D.evolution f)
    (f:=fun _ => ∫ y, f y ∂D.selfAffine) (fun _ => ‖f‖)
    (fun n => (D.evolution_continuous f n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => D.evolution_bound f x n)
    (Eventually.of_forall fun y => D.evolution_limit f y)
  simp only [integral_evolution f hν,integral_const,probReal_univ,one_smul] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

end DIFS

end DiagonalDimension

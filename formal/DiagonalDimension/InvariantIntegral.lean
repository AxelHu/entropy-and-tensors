import DiagonalDimension.Evolution

/-! For a fixed measure all generations have the same integral. -/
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
variable (f : BoundedContinuousFunction (I → ℝ) ℝ) (x : I → ℝ)

variable {D} {ν : Measure (I → ℝ)} [IsProbabilityMeasure ν]
variable (hν : ν = Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • ν.map (D.act a)))
include hν

lemma integral_one :
    (∫ y, f y ∂ν) = ∑ a, D.μ.p a * ∫ y, D.actTest f a y ∂ν := by
  have hi := f.integrable ν
  rw [hν] at hi
  calc
    _ = ∫ y, f y ∂Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • ν.map (D.act a)) := by
      exact congrArg (fun μ => ∫ y, f y ∂μ) hν
    _ = _ := by
      rw [integral_sum_measure hi,tsum_fintype]
      refine sum_congr rfl fun a _ => ?_
      rw [integral_smul_measure,ENNReal.toReal_ofReal (D.μ.nn a),
        integral_map (D.act_continuous a).aemeasurable f.continuous.aestronglyMeasurable]
      rfl

lemma integral_evolution (n : ℕ) :
    (∫ y, D.evolution f n y ∂ν) = ∫ y, f y ∂ν := by
  induction n generalizing f with
  | zero =>
    have he : D.evolution f 0 = ⇑f := by
      funext x
      simp [evolution,actWord,L,B,rat,trn]
    rw [he]
  | succ n ih =>
    have he : D.evolution f (n+1) = fun y =>
        ∑ a, D.μ.p a * D.evolution (D.actTest f a) n y := funext fun y => D.evolution_succ f y n
    rw [he,integral_finset_sum _ (fun a _ =>
      (D.evolution_integrable (D.actTest f a) n ν).const_mul (D.μ.p a)), integral_one f hν]
    exact sum_congr rfl fun a _ => by rw [integral_const_mul,ih]

end DIFS

end DiagonalDimension

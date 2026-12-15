import SimilarityDimension.Stationary

/-! All finite generations have the same integral against any fixed probability measure. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)


open Metric MeasureTheory Filter Topology
variable (f : BoundedContinuousFunction E ℝ) (x : E)

def evolution (n : ℕ) (x : E) := mean (D.law n) fun v => f (D.F v x)

lemma evolution_continuous (n : ℕ) : Continuous (D.evolution f n) := by
  unfold evolution mean
  exact continuous_finset_sum _ fun v _ =>
    continuous_const.mul (f.continuous.comp (show Continuous (D.F v) by unfold F;fun_prop))

lemma evolution_bound (n : ℕ) : ‖D.evolution f n x‖ ≤ ‖f‖ := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (g:=fun v => (D.law n).p v * ‖f‖) ?_) (mean_const _ _).le
  intro v _
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ((D.law n).nn v)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) ((D.law n).nn v)

def actTest (a : A) := f.compContinuous ⟨D.letter a,D.letter_continuous a⟩

lemma evolution_succ (n : ℕ) :
    D.evolution f (n+1) x =
      ∑ a, D.μ.p a * D.evolution (D.actTest f a) n x := by
  rw [evolution,mean_cons]
  simp only [D.actWord_lead]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

lemma evolution_integrable (n : ℕ) (ν : Measure E) [IsProbabilityMeasure ν] :
    Integrable (D.evolution f n) ν :=
  (integrable_const ‖f‖).mono' (D.evolution_continuous f n).aestronglyMeasurable
    (Eventually.of_forall fun x => D.evolution_bound f x n)

variable {D} {ν : Measure E} [IsProbabilityMeasure ν]
variable (hν : ν = Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • ν.map (D.letter a)))
include hν

lemma integral_one :
    (∫ y, f y ∂ν) = ∑ a, D.μ.p a * ∫ y, D.actTest f a y ∂ν := by
  have hi := f.integrable ν
  rw [hν] at hi
  calc
    _ = ∫ y, f y ∂Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • ν.map (D.letter a)) := by
      exact congrArg (fun μ => ∫ y, f y ∂μ) hν
    _ = _ := by
      rw [integral_sum_measure hi,tsum_fintype]
      refine sum_congr rfl fun a _ => ?_
      rw [integral_smul_measure,ENNReal.toReal_ofReal (D.μ.nn a),
        integral_map (D.letter_continuous a).aemeasurable f.continuous.aestronglyMeasurable]
      rfl

lemma integral_evolution (n : ℕ) :
    (∫ y, D.evolution f n y ∂ν) = ∫ y, f y ∂ν := by
  induction n generalizing f with
  | zero =>
    have he : D.evolution f 0 = ⇑f := by
      funext x
      simp [evolution,F,L,O,B,rat,trn,rot,one_apply]
    rw [he]
  | succ n ih =>
    have he : D.evolution f (n+1) = fun y =>
        ∑ a, D.μ.p a * D.evolution (D.actTest f a) n y := funext fun y => D.evolution_succ f y n
    rw [he,integral_finset_sum _ (fun a _ =>
      (D.evolution_integrable (D.actTest f a) n ν).const_mul (D.μ.p a)), integral_one f hν]
    exact sum_congr rfl fun a _ => by rw [integral_const_mul,ih]


end SIFS

end SimilarityDimension

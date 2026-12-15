import DiagonalDimension.FixedPoint
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A bounded continuous observable averaged over each generation of words. -/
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

def actWord (v : W A n) (x : I → ℝ) := D.B v + D.L v * x

omit [Fintype I] in
lemma actWord_lead (a : A) (v : W A n) :
    D.actWord (prepend a v) x = D.act a (D.actWord v x) := by
  have he : D.L (prepend a v) = D.r a * D.L v := by
    simp [L,prepend,List.ofFn_succ,rat]
  rw [actWord,B_pre,he,act,actWord,mul_add,←mul_assoc,add_assoc]

def evolution (n : ℕ) (x : I → ℝ) := mean (D.law n) fun v => f (D.actWord v x)

omit [Fintype I] in
lemma evolution_continuous (n : ℕ) : Continuous (D.evolution f n) := by
  unfold evolution mean
  exact continuous_finset_sum _ fun _ _ =>
    continuous_const.mul (f.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))

omit [Fintype I] in
lemma evolution_bound (n : ℕ) : ‖D.evolution f n x‖ ≤ ‖f‖ := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (g:=fun v => (D.law n).p v * ‖f‖) ?_) (mean_const _ _).le
  intro v _
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ((D.law n).nn v)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) ((D.law n).nn v)

lemma evolution_integrable (n : ℕ) (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν] :
    Integrable (D.evolution f n) ν :=
  (integrable_const ‖f‖).mono' (D.evolution_continuous f n).aestronglyMeasurable
    (Eventually.of_forall fun x => D.evolution_bound f x n)

def actTest (a : A) := f.compContinuous ⟨D.act a,D.act_continuous a⟩

omit [Fintype I] in
lemma evolution_succ (n : ℕ) :
    D.evolution f (n+1) x =
      ∑ a, D.μ.p a * D.evolution (D.actTest f a) n x := by
  rw [evolution,mean_cons]
  simp only [D.actWord_lead]
  rfl

end DIFS

end DiagonalDimension

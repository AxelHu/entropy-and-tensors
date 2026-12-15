import RealOverlap.Threshold
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

/-! Integrating both tail conventions by finite superpositions of half-open intervals. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open MeasureTheory
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

private def gapCell (b : Bool) (x : ℝ) :=
  if b then Set.Ico 0 x else Set.Ioc 0 x

private lemma inGap (b : Bool) (x y u : ℝ) :
    u ∈ gapCell b (y-x) ↔ before b 0 u ∧ ¬before b y (x+u) := by
  cases b <;> simp [gapCell] <;> intro _ <;> constructor <;> intro h <;> linarith

private lemma gap_i (b : Bool) (d : ℝ) :
    Integrable ((gapCell b d).indicator (1 : ℝ → ℝ)) := by
  cases b
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  · exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const measure_Ico_lt_top.ne)

private lemma gap_area (b : Bool) (d : ℝ) :
    ∫ u, (gapCell b d).indicator (1 : ℝ → ℝ) u = max d 0 := by
  cases b
  · simp only [gapCell, Bool.false_eq_true, if_false,
      integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero]
  · simp only [gapCell, if_true,
      integral_indicator_one measurableSet_Ico, Real.volume_real_Ico, sub_zero]

private lemma tail_repr (X : Ω → ℝ) (b : Bool) :
    tail μ X b = fun u => ∑ x, μ.p x * ∑ y, μ.p y *
      (gapCell b (X y-X x)).indicator (1 : ℝ → ℝ) u := by
  funext u
  by_cases hu : before b 0 u
  · rw [tail, if_pos hu]
    refine sum_congr rfl fun x _ => congrArg (μ.p x * ·) ?_
    rw [cdf, mass, sum_filter, ← μ.total, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [Set.indicator, inGap, hu, true_and, Pi.one_apply]
    split <;> simp_all
  · simp [tail, hu, Set.indicator, inGap]

lemma tail_i (X : Ω → ℝ) (b : Bool) : Integrable (tail μ X b) := by
  rw [tail_repr]
  exact integrable_finset_sum _ (fun x _ => Integrable.const_mul
    (integrable_finset_sum _ (fun y _ => (gap_i b _).const_mul (μ.p y))) (μ.p x))

/-- Mean pair distance on the real line. -/
def dispersion (X : Ω → ℝ) :=
  ∑ x, μ.p x * ∑ y, μ.p y * |X y-X x|

lemma dispersion_nn (X : Ω → ℝ) : 0 ≤ dispersion μ X :=
  sum_nonneg fun x _ => mul_nonneg (μ.nn x)
    (sum_nonneg fun y _ => mul_nonneg (μ.nn y) (abs_nonneg _))

@[simp] lemma dispersion_neg (X : Ω → ℝ) :
    dispersion μ (fun x => -X x) = dispersion μ X := by
  simp only [dispersion, neg_sub_neg]
  exact sum_congr rfl fun x _ => congrArg (μ.p x * ·)
    (sum_congr rfl fun y _ => congrArg (μ.p y * ·) (abs_sub_comm _ _))

private lemma area_aux (X : Ω → ℝ) (b : Bool) :
    (∫ u, tail μ X b u) = ∑ x, μ.p x * ∑ y, μ.p y * max (X y-X x) 0 := by
  rw [tail_repr, integral_finset_sum]
  · refine sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, integral_finset_sum]
    · simp only [integral_const_mul, gap_area]
    · exact fun y _ => (gap_i b _).const_mul (μ.p y)
  · exact fun x _ => Integrable.const_mul
      (integrable_finset_sum _ (fun y _ => (gap_i b _).const_mul (μ.p y))) (μ.p x)

theorem tail_area (X : Ω → ℝ) (b : Bool) :
    2 * (∫ u, tail μ X b u) = dispersion μ X := by
  rw [area_aux, two_mul]
  simp only [dispersion, mul_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases le_total (X x) (X y) with h|h
  · rw [max_eq_left (by linarith : 0 ≤ X y - X x),
      max_eq_right (by linarith : X x - X y ≤ 0), abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_right (by linarith : X y - X x ≤ 0),
      max_eq_left (by linarith : 0 ≤ X x - X y), abs_of_nonpos (by linarith)]
    ring

end RealOverlap

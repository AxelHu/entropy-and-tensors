import RealOverlap.Areas

/-! The two independent one-dimensional profiles give a bilinear tail bound. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open MeasureTheory
variable {A B : Type*} [Fintype A] [Fintype B]
  (μ : Law A) (ν : Law B) (X : A → ℝ) (Y : B → ℝ)

def flux (b : Bool) (z : A × B) (u : ℝ) :=
  (productLaw μ ν).p z * contrast μ ν X Y b z u

def totalFlux (b : Bool) (u : ℝ) := ∑ z, flux μ ν X Y b z u

lemma flux_nn (b : Bool) (z : A × B) (u : ℝ) : 0 ≤ flux μ ν X Y b z u :=
  mul_nonneg ((productLaw μ ν).nn z) (contrast_nn ..)

lemma totalFlux_nn (b : Bool) (u : ℝ) : 0 ≤ totalFlux μ ν X Y b u :=
  sum_nonneg fun z _ => flux_nn μ ν X Y b z u

lemma totalFlux_le (b : Bool) (u : ℝ) :
    totalFlux μ ν X Y b u ≤ 18 * √(2 * tail μ X b u) * √(2 * tail ν Y b u) := by
  calc
    _ = 2 * (∑ x, μ.p x * profile μ X b x u) * ∑ y, ν.p y * profile ν Y b y u := by
      simp only [totalFlux, Fintype.sum_prod_type, flux, productLaw, contrast,
        mul_sum, sum_mul]
      rw [sum_comm (s := univ) (t := univ)
        (f := fun y x => 2 * (μ.p x * profile μ X b x u) * (ν.p y * profile ν Y b y u))]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring
    _ ≤ 2 * (3 * √(2 * tail μ X b u)) * (3 * √(2 * tail ν Y b u)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (profile_sum μ X b u) zero_le_two)
        (profile_sum ν Y b u) (sum_nonneg fun y _ => mul_nonneg (ν.nn y) (profile_nn ..))
        (by positivity)
    _ = _ := by ring

lemma flux_quadratic (b : Bool) (u r : ℝ) :
    totalFlux μ ν X Y b u * r ≤
      18 * ((r*r) * tail μ X b u + tail ν Y b u) := by
  have ha := tail_nn μ X b u
  have hb := tail_nn ν Y b u
  rcases le_total r 0 with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (totalFlux_nn ..) h)
      (by rw [← sq]; positivity)
  have he := sq_nonneg (r * √(2 * tail μ X b u) - √(2 * tail ν Y b u))
  rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at he
  linarith [mul_le_mul_of_nonneg_right (totalFlux_le μ ν X Y b u) h]

private lemma measurable_profile (b : Bool) (x : A) :
    Measurable (profile μ X b x) := by
  have hc : Measurable (fun u => cdf μ X b (X x + u)) := by
    simp only [cdf, mass, sum_filter]
    refine Finset.measurable_sum _ fun y _ => ?_
    apply Measurable.ite _ measurable_const measurable_const
    cases b
    · simp only [before_false]
      exact measurableSet_lt measurable_const (measurable_const.add measurable_id)
    · simp only [before_true]
      exact measurableSet_le measurable_const (measurable_const.add measurable_id)
  apply Measurable.ite _ (((measurable_const.sub hc).div hc).sqrt) measurable_const
  cases b
  · simp only [before_false]
    exact measurableSet_lt measurable_const measurable_id
  · simp only [before_true]
    exact measurableSet_le measurable_const measurable_id

lemma flux_i (b : Bool) (z : A × B) : Integrable (flux μ ν X Y b z) := by
  have hi := ((tail_i μ X b).add (tail_i ν Y b)).const_mul (18 : ℝ)
  apply hi.mono'
  · exact (measurable_const.mul ((measurable_const.mul
      (measurable_profile μ X b z.1)).mul (measurable_profile ν Y b z.2))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (flux_nn ..)]
    have hf : flux μ ν X Y b z u ≤ totalFlux μ ν X Y b u :=
      single_le_sum (fun w _ => flux_nn μ ν X Y b w u) (mem_univ z)
    exact hf.trans (by simpa using flux_quadratic μ ν X Y b u 1)

end RealOverlap

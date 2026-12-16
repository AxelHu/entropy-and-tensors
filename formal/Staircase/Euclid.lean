import Staircase.Cluster
import Staircase.Smooth
import Mathlib.Data.Real.Sqrt

/-! Explicit Euclidean distance and derivative inequalities, without relying on a change of norm. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

noncomputable section

def eu (x y : E) : ℝ := Real.sqrt ((x.1-y.1)^2+(x.2-y.2)^2)

lemma eu_compare (x y : E) : dist x y ≤ eu x y ∧ eu x y ≤ 2*dist x y := by
  have hs : 0 ≤ eu x y := Real.sqrt_nonneg _
  have he : eu x y ^ 2 = (x.1-y.1)^2+(x.2-y.2)^2 := Real.sq_sqrt (by positivity)
  have h1 := sq_le_sq.mpr ((components x y).1.trans (le_abs_self (dist x y)))
  have h2 := sq_le_sq.mpr ((components x y).2.trans (le_abs_self (dist x y)))
  constructor
  · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    constructor <;> rw [abs_le] <;> constructor <;>
      nlinarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  · nlinarith [dist_nonneg (x:=x) (y:=y)]

lemma eu_bounds (f : E → E) (h1 : ∀ a b, dist (f a) (f b) ≤ dist a b / 8)
    (h2 : ∀ a b, dist a b ≤ 8192*dist (f a) (f b)) (x y : E) :
    eu x y ≤ 16384 * eu (f x) (f y) ∧ eu (f x) (f y) ≤ eu x y / 4 := by
  constructor <;> linarith [eu_compare x y,eu_compare (f x) (f y),h1 x y,h2 x y]

lemma eu_holder {f : E → E} (h : LipschitzWith 1 (fderiv ℝ f)) (x y v : E) :
    eu (fderiv ℝ f x v) (fderiv ℝ f y v) ≤ 2 * eu x y * eu v 0 := by
  have hp := h.dist_le_mul x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm_sub] at hp
  have hq := (eu_compare v 0).1
  rw [dist_zero_right] at hq
  have hr := eu_compare (fderiv ℝ f x v) (fderiv ℝ f y v)
  have ha := hr.2
  rw [dist_eq_norm_sub] at ha
  have hb := (fderiv ℝ f x - fderiv ℝ f y).le_opNorm v
  rw [ContinuousLinearMap.sub_apply] at hb
  have hc := mul_le_mul (hp.trans (eu_compare x y).1) hq (norm_nonneg _)
      ((dist_nonneg (x:=x) (y:=y)).trans (eu_compare x y).1)
  linarith
end

end Staircase

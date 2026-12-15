import ReuleauxGaps.Weight

/-! The factor 9/10 in the symmetric energy bound. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter

def cost (u : ℝ → ℝ) (x : ℝ) := x*(u x)^2
def charge (u : ℝ → ℝ) (z : ℝ × ℝ) := cost u z.1 * J z.1 z.2

lemma charge_bound {u : ℝ → ℝ} (hm : Measurable u)
    (hu : Integrable (cost u) area) :
    Integrable (charge u) (area.prod area) ∧
    (∫ z, charge u z ∂area.prod area) ≤ 2 * ∫ x, cost u x ∂area := by
  have meas : Measurable (charge u) :=
    (measurable_fst.mul ((hm.comp measurable_fst).pow_const 2)).mul
      (measurable_fst.div ((measurable_fst.max measurable_snd).pow_const 2))
  have row (x : ℝ) (hx : x ∈ half) :
      (∫ y, ‖charge u (x,y)‖ ∂area) ≤ 2 * cost u x := by
    have hc := mul_nonneg hx.1.le (sq_nonneg (u x))
    change 0 ≤ cost u x at hc
    simp only [charge,Real.norm_of_nonneg (mul_nonneg hc (J_nonneg hx.1 _)),integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left (J_row hx) hc]
  have hi : Integrable (charge u) (area.prod area) := by
    apply (integrable_prod_iff meas.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_half] with x hx
      exact (J_int hx.1).const_mul (cost u x)
    · apply (hu.const_mul 2).mono' meas.aestronglyMeasurable.norm.integral_prod_right'
      filter_upwards [ae_half] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact row x hx
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_left (hu.const_mul 2)
  filter_upwards [ae_half] with x hx
  exact (le_trans (le_abs_self _) (norm_integral_le_integral_norm (fun y => charge u (x,y)))).trans
    (row x hx)

lemma absorb {s t x y z : ℝ} (hs : 0 < s)
    (h : |z| ≤ 3/2 * (s*t)/(max s t)^2) :
    z*(x*y) ≤ 3/4 * (s*x^2 * J s t + t*y^2 * J t s) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  unfold J
  rw [max_comm t s]
  have hm : 0 < max s t := hs.trans_le (le_max_left _ _)
  field_simp
  nlinarith only [sq_nonneg (s*|x|-t*|y|), sq_abs x,sq_abs y]

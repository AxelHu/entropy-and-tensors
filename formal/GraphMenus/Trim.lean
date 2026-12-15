import GraphMenus.Jung

/-! Clamped inverse radii. The defects below are dimensionless. -/
open Finset
noncomputable section
namespace GraphMenus.Trim

def rad (r : ℝ) := max r (1/100)
def wt (r : ℝ) := (rad r)⁻¹
def defect (u r : ℝ) := rad r/u+u*wt r-2
def excess (a b d : ℝ) := max (d-(a+b)) 0
def slack (a b d : ℝ) := max (a+b-d) 0

theorem rad_pos (r : ℝ) : 0 < rad r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
theorem wt_pos (r : ℝ) : 0 < wt r := inv_pos.mpr (rad_pos r)
theorem wt_bound (r : ℝ) : wt r ≤ 100 := by
  rw [wt, inv_le_iff_one_le_mul₀ (rad_pos r)]
  linarith only [show (1:ℝ)/100 ≤ rad r from le_max_right _ _]

@[simp] theorem wt_mul (r : ℝ) : wt r * rad r = 1 := inv_mul_cancel₀ (rad_pos r).ne'

theorem defect_nn {u : ℝ} (hu : 1 ≤ u) (r : ℝ) : 0 ≤ defect u r := by
  have hu' : 0 < u := by linarith
  unfold defect wt
  field_simp [rad_pos r]
  rw [zero_mul,sub_nonneg,le_div_iff₀ (rad_pos r)]
  nlinarith [sq_nonneg (rad r-u)]

theorem clamp {u r : ℝ} (hu : 1 ≤ u) (hr : 0 ≤ r) :
    9000 * (rad r-r) ≤ defect u r := by
  rcases le_total r (1/100) with h | h
  · have hw : wt r = 100 := by unfold wt rad; rw [max_eq_right h];norm_num
    rw [defect,hw,rad,max_eq_right h]
    linarith only [hu,hr,show 0 ≤ (1:ℝ)/100/u from div_nonneg (by norm_num) (by linarith)]
  · simpa only [show rad r = r from max_eq_left h,sub_self,mul_zero] using defect_nn hu r

theorem tail {u r : ℝ} (hu : 1 ≤ u) (hv : u ≤ 101/100)
    (hr : 4 < rad r) : rad r ≤ 2*defect u r := by
  have hu' : 0 < u := by linarith
  have h1 : (99/100:ℝ)*rad r ≤ rad r/u := (le_div_iff₀ hu').mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hv (rad_pos r).le,rad_pos r])
  by_cases h : 5 ≤ rad r
  · unfold defect
    linarith only [h,h1,mul_nonneg hu'.le (wt_pos r).le]
  have h2 : (1:ℝ)/5 ≤ wt r := by
    have hh := le_of_not_ge h
    nlinarith only [mul_le_mul_of_nonneg_left hh (wt_pos r).le,wt_mul r]
  unfold defect
  nlinarith only [hr,h1,show 1/5 ≤ u*wt r by nlinarith [wt_pos r]]

theorem slack_bound {u : ℝ} (hu : 1 ≤ u) (hv : u ≤ 101/100) (a b : ℝ) {d : ℝ}
    (hd : 0 ≤ d) :
    slack a b d ≤ 4*((wt a+wt b)*slack a b d)+2*(defect u a+defect u b) := by
  have h0 := defect_nn hu a
  have h1 := defect_nn hu b
  have h2 : 0 ≤ slack a b d := le_max_right _ _
  by_cases h : 4 < rad a ∧ 4 < rad b
  · have hs : slack a b d ≤ rad a+rad b := max_le
      (by linarith only [hd,show a ≤ rad a from le_max_left _ _,show b ≤ rad b from le_max_left _ _])
      (add_nonneg (rad_pos a).le (rad_pos b).le)
    linarith only [hs,tail hu hv h.1,tail hu hv h.2,
      mul_nonneg (add_nonneg (wt_pos a).le (wt_pos b).le) h2]
  have hx : 1 ≤ 4*(wt a+wt b) := by
    by_cases ha : 4 < rad a
    · have hb : rad b ≤ 4 := le_of_not_gt fun hb => h ⟨ha,hb⟩
      nlinarith only [mul_le_mul_of_nonneg_left hb (wt_pos b).le,wt_mul b,wt_pos a]
    have hh := le_of_not_gt ha
    nlinarith only [mul_le_mul_of_nonneg_left hh (wt_pos a).le,wt_mul a,wt_pos b]
  nlinarith only [h0,h1,mul_le_mul_of_nonneg_right hx h2]
end GraphMenus.Trim

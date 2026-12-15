import PlaneDiameter.Universal

/-! All directions between the two side vectors support the reference body at the same corner. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma ray_re (a : ℝ) (x : ℂ) : (turn a*x).re ≤ ‖x‖ := by
  simpa [norm_mul,norm_turn] using (turn a*x).re_le_norm

lemma polar (x : ℂ) : turn (-x.arg) * x = (‖x‖:ℂ) := by
  calc
    _ = turn (-x.arg)*spoke x.arg ‖x‖ := by
      congr 1
      exact (norm_mul_exp_arg_mul_I x).symm
    _ = _ := by rw [spoke_shift]; simp [spoke,turn]

lemma end_support {z : ℂ} {a : ℝ} (h : ‖z - turn a‖ ≤ 1) :
    0 ≤ (turn (-a)*z).re := by
  have hl := ray_re (-a) (turn a-z)
  rw [mul_sub, mul_comm (turn (-a)) (turn a),unrotate,sub_re,one_re,norm_sub_rev] at hl
  linarith

lemma interpolate_normal {t : ℝ} (ht : |t| ≤ π/6) {z : ℂ}
    (h₁ : 0 ≤ (turn (-(π/6))*z).re) (h₂ : 0 ≤ (turn (π/6)*z).re) :
    0 ≤ (turn (-t)*z).re := by
  have e (x : ℝ) : (turn x).im = Real.sin x := by
    have h := turn_Tre x
    simp only [Complex.mul_I_re,neg_inj] at h
    exact h
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hs : 0 ≤ Real.sin (π/6+t) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [Real.pi_pos])
  have hd : 0 ≤ Real.sin (π/6-t) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [Real.pi_pos])
  have he :
      (2*Real.sin (π/6)*Real.cos (π/6)) * (turn (-t)*z).re =
      Real.sin (π/6+t)*(turn (-(π/6))*z).re +
      Real.sin (π/6-t)*(turn (π/6)*z).re := by
    simp only [Real.sin_add,Real.sin_sub,mul_re,turn_re,e,Real.cos_neg,Real.sin_neg]
    ring
  have hp : 0 < 2*Real.sin (π/6)*Real.cos (π/6) := by
    rw [Real.sin_pi_div_six,Real.cos_pi_div_six]
    positivity
  apply nonneg_of_mul_nonneg_right _ hp
  rw [he]
  exact add_nonneg (mul_nonneg hs h₁) (mul_nonneg hd h₂)

lemma normal {x : ℂ} (hx : x ∈ reuleaux) (j : Fin 3) {t : ℝ} (ht : |t| ≤ π/6) :
    0 ≤ (turn (-(center j+t))*(x-vertex j)).re := by
  rw [neg_add_rev,turn_add,mul_assoc]
  apply interpolate_normal ht
  · have h := hx (j-1)
    rw [dist_eq_norm,show x - vertex (j-1) = x-vertex j-(vertex (j-1)-vertex j) by abel,
      (arc_ends j).1] at h
    have h' := end_support h
    rwa [neg_add_rev,turn_add,mul_assoc] at h'
  · have h := hx (j+1)
    rw [dist_eq_norm,show x - vertex (j+1) = x-vertex j-(vertex (j+1)-vertex j) by abel,
      (arc_ends j).2] at h
    have h' := end_support h
    rwa [neg_add_rev,neg_neg,turn_add,mul_assoc] at h'

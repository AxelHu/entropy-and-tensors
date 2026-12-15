import PlaneDiameter.SixSectors

/-! Width one is equivalently the presence of a diametrical pair in each direction. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def WidthOne (X : Set ℂ) :=
  ∀ a : ℝ, ∃ x∈X, ∃ y∈X, (turn a * (x-y)).re = 1

lemma all_corners (j : Fin 3) : vertex j ∈ reuleaux := by
  simpa only [add_sub_cancel_right] using corner_mem (j+1)

lemma normal_pair (j : Fin 3) {t : ℝ} (ht : |t| ≤ π/6) :
    turn (center j+t)+vertex j ∈ reuleaux := by
  have h : |6*t/π| ≤ 1 := by
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<6),
      div_le_iff₀ Real.pi_pos]
    linarith
  have he := one_arc j h
  rw [show (6*t/π)*π/6=t by field_simp] at he
  exact he

theorem unit_width : WidthOne reuleaux := by
  intro a
  obtain ⟨j,t,ht,he|he⟩ := choose_arc a
  · refine ⟨_,normal_pair j ht,_,all_corners j,?_⟩
    rw [he,add_sub_cancel_right,mul_comm,unrotate,one_re]
  · refine ⟨_,all_corners j,_,normal_pair j ht,?_⟩
    rw [he,show vertex j-(turn (center j+t)+vertex j) = -turn (center j+t) by abel,
      neg_mul_neg,mul_comm,unrotate,one_re]

lemma recover_direction {w : ℂ} (hw : ‖w‖ ≤ 1) (he : w.re = 1) : w = 1 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [Complex.sq_norm,Complex.normSq_apply,he] at h
  apply Complex.ext
  · exact he
  · rw [one_im]
    nlinarith

lemma any_direction {X : Set ℂ} (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1)
    (hw : WidthOne X) {z : ℂ} (hz : ‖z‖ = 1) : ∃ x∈X, ∃ y∈X, x-y=z := by
  obtain ⟨x,hx,y,hy,he⟩ := hw (-z.arg)
  have hu : ‖turn (-z.arg)*(x-y)‖ ≤ 1 := by
    rw [norm_mul,norm_turn,one_mul,←dist_eq_norm]
    exact h x hx y hy
  refine ⟨x,hx,y,hy,?_⟩
  apply mul_left_cancel₀ (show turn (-z.arg) ≠ 0 by simp [turn])
  rw [recover_direction hu he,polar,hz,ofReal_one]

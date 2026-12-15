import PlaneDiameter.Equilateral

/-! The reference trace is contained in the solid Reuleaux triangle. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma short_chord {a b : ℝ} (h : |a-b| ≤ π/3) : ‖turn a-turn b‖ ≤ 1 := by
  have hm := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show π/3 ≤ π by linarith [Real.pi_pos]) h
  rw [Real.cos_abs,Real.cos_pi_div_three] at hm
  have ht := spoke_law a b 1 1
  simp only [spoke,ofReal_one,one_mul] at ht
  nlinarith [norm_nonneg (turn a-turn b)]

lemma one_arc (j : Fin 3) {t : ℝ} (ht : |t| ≤ 1) :
    turn (center j + t*π/6) + vertex j ∈ reuleaux := by
  intro i
  have h : i = j ∨ i = j-1 ∨ i = j+1 := by fin_cases i <;> fin_cases j <;> decide
  rcases h with h|h|h
  · rw [h,dist_eq_norm,add_sub_cancel_right,norm_turn]
  · rw [h,dist_eq_norm,show turn (center j + t*π/6) + vertex j - vertex (j-1) =
        turn (center j + t*π/6) - (vertex (j-1) - vertex j) by abel,(arc_ends j).1]
    apply short_chord
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right (abs_le.mp ht).1 Real.pi_pos.le,
      mul_le_mul_of_nonneg_right (abs_le.mp ht).2 Real.pi_pos.le]
  · rw [h,dist_eq_norm,show turn (center j + t*π/6) + vertex j - vertex (j+1) =
        turn (center j + t*π/6) - (vertex (j+1) - vertex j) by abel,(arc_ends j).2]
    apply short_chord
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right (abs_le.mp ht).1 Real.pi_pos.le,
      mul_le_mul_of_nonneg_right (abs_le.mp ht).2 Real.pi_pos.le]

lemma corner_mem (j : Fin 3) : vertex (j-1) ∈ reuleaux := by
  have h := one_arc j (t:=1) (by norm_num)
  rw [one_mul,←(arc_ends j).1,sub_add_cancel] at h
  exact h

lemma core_subset : core ⊆ reuleaux := by
  rintro z ⟨j,t,⟨ht,rfl⟩|⟨_,rfl⟩⟩
  · simpa only [xArc, mul_zero, add_zero, radial, beta, sub_zero, radius_circ,
      Complex.real_smul, sub_eq_add_neg,neg_zero,vertex,spoke] using one_arc j ht
  · have h := corner_mem j
    rw [plus_vertex] at h
    simpa only [yArc,mul_zero,add_zero,radial,beta,sub_zero,radius_circ,
      Complex.real_smul,spoke] using h

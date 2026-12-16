import Staircase.Attractor

/-! The linear parts of iterates and their action along a shelf. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

noncomputable section

lemma F_hor (n : ℕ) (z : E) : (F^[n] z).1 = r^n*z.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    dsimp [F]
    rw [ih];ring

lemma F_vert (n : ℕ) (z w : E) :
    (F^[n] z).2 - (F^[n] w).2 = b^n*(z.2-w.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    dsimp [F]
    linear_combination b * ih

lemma G_vert (n : ℕ) (z : E) : (G^[n] z).2 = r^n*z.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    dsimp [G]
    rw [ih];ring

lemma shelf (n : ℕ) {z : E} (hz : z ∈ square) :
    r^n/2 ≤ (G^[n] (F z)).2 ∧ (G^[n] (F z)).2 ≤ r^n := by
  rw [G_vert]
  have ht := (F_bound hz).2
  have hp := pow_pos r_pos n
  constructor <;> nlinarith

lemma shelf_hor (n : ℕ) {z w : E} (hz : z ∈ square) (hw : w ∈ square) :
    (G^[n] (F z)).1 - (G^[n] (F w)).1 = b^n*((F z).1-(F w).1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    dsimp only [G]
    rw [stair_eq n (shelf n hz).1 (shelf n hz).2,
        stair_eq n (shelf n hw).1 (shelf n hw).2]
    linear_combination b * ih

lemma upper (n : ℕ) {z : E} (hz : z ∈ square) :
    1 - (G^[n] z).1 ≤ 2*(r^n)^2 := by
  induction n with
  | zero =>
    have := hz.1.1
    rw [Function.iterate_zero_apply,pow_zero]
    linarith
  | succ n ih =>
    obtain ⟨lo,hi⟩ := hz.2
    have hge := (G_maps.iterate n hz).2.1
    have hle : (G^[n] z).2 ≤ r^n := by
      rw [G_vert]
      exact mul_le_of_le_one_right (pow_pos r_pos n).le hi
    have hh := stair_upper hge hle
    rw [Function.iterate_succ_apply',pow_succ r n]
    dsimp only [G]
    have h0 := sq_nonneg (r^n)
    unfold b r at *
    linarith

lemma lower (n : ℕ) {z : E} (hz : z ∈ square) :
    (r^n)^2/64 ≤ 1 - (G^[n] (F z)).1 := by
  cases n with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero]
    have := (F_bound hz).1.2
    unfold r at this
    linarith
  | succ n =>
    have hm := (G_maps.iterate n (F_maps hz)).1.2
    have hh := stair_lower n (shelf n hz).1
    rw [Function.iterate_succ_apply',pow_succ r n]
    dsimp only [G]
    unfold b r at *
    linarith
end

end Staircase

import ExactTuza.System

/-! Elementary lower bounds for choose(s+b,b) and their reciprocal-weight consequences. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

lemma choose_lower (s b : ℕ) : s^b ≤ b^b*(s+b).choose b := by
  have h := (s+b).pow_sub_le_descFactorial b
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact (Nat.pow_le_pow_left (by omega : s ≤ s+b+1-b) b).trans
    (h.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow b)))

lemma choose_block {n s b : ℕ} (hb : 0 < b) (hs : n*b ≤ s) :
    n^b ≤ (s+b).choose b := by
  have h := (Nat.pow_le_pow_left hs b).trans (choose_lower s b)
  rw [mul_pow,mul_comm] at h
  exact le_of_mul_le_mul_left h (pow_pos hb _)

lemma cost_unit (s b : ℕ) : (↑((s+b).choose b):ℝ)*mass s b = 1 := by
  have h : (0:ℝ) < (s+b).choose b := by exact_mod_cast Nat.choose_pos (by omega)
  rw [mass,← mul_div_assoc,mul_one,div_self h.ne']

lemma long_mass {m s b : ℕ} (hb : 2 ≤ b) (hm : 0 < m) (hs : m ≤ s) :
    (m:ℝ)^2 * mass s b ≤ (b:ℝ)^b := by
  have hl : m^2 ≤ b^b*(s+b).choose b :=
    (Nat.pow_le_pow_right hm hb).trans ((Nat.pow_le_pow_left hs b).trans (choose_lower s b))
  refine (mul_le_mul_of_nonneg_right
    (show (m:ℝ)^2 ≤ (b:ℝ)^b * (s+b).choose b by exact_mod_cast hl)
    (mass_nonneg s b)).trans_eq ?_
  rw [mul_assoc,cost_unit,mul_one]

end ExactTuza

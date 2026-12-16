import OscillatingBox.Weights

/-! Explicit logarithmic bounds, with a linear error at the square times. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def smallRate : ℝ := 1 + Real.log (8/7) / Real.log 2

lemma log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma rate_lt : smallRate < 6/5 := by
  have hh := Real.log_lt_log (show 0 < (8/7:ℝ)^5 by positivity)
    (show (8/7:ℝ)^5 < 2 by norm_num)
  rw [Real.log_pow] at hh
  norm_num at hh
  rw [smallRate,add_comm,←lt_sub_iff_add_lt,div_lt_iff₀ log_two]
  linarith

lemma log_six : Real.log 6 ≤ 3 * Real.log 2 := by
  have h := Real.log_le_log (show (0:ℝ) < 6 by norm_num) (show (6:ℝ) ≤ 2^3 by norm_num)
  rw [Real.log_pow] at h
  simpa using h

lemma small_id : smallRate * Real.log 2 = Real.log 2 + Real.log (8/7) := by
  rw [smallRate,add_mul,one_mul,div_mul_cancel₀ _ log_two.ne']

lemma price_scale {r : ℕ} (hr : 4 ≤ r) :
    (r:ℝ)^2 + 4 ≤ 2^(2*r+1) := by
  have hh : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  have hk : (4:ℝ) ≤ r := by exact_mod_cast hr
  rw [pow_succ _ (2*r),mul_comm 2 r,pow_mul]
  nlinarith

def boundR (r : ℕ) : ℝ :=
  2^(2*r+1) * (8/7)^(r^2+24) * (2^(2*r+1) * 2^(r^2+r+25))

lemma price {r : ℕ} (hr : 4 ≤ r) :
    (mass (r^2) : ℝ) * (((r:ℝ)^2+4) * 2^(r^2+r+25)) ≤ boundR r := by
  have h := mass_le (r^2)
  push_cast at h
  have h₀ := price_scale hr
  unfold boundR
  apply mul_le_mul _ (mul_le_mul_of_nonneg_right h₀ (by positivity)) (by positivity)
    (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma bound_pos (r : ℕ) : 0 < boundR r := by unfold boundR; positivity

lemma bound_log {r : ℕ} (hr : 4 ≤ r) :
    Real.log (boundR r) ≤
      (smallRate * (r:ℝ)^2 + 32*r) * Real.log 2 := by
  unfold boundR
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  push_cast
  have h₀ : 4 ≤ (r:ℝ) := by exact_mod_cast hr
  have h₁ := Real.log_le_log (show (0:ℝ)<8/7 by norm_num) (show (8/7:ℝ)≤2 by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right h₀ log_two.le
  have h₃ := congrArg (fun x : ℝ => x * (r:ℝ)^2) small_id
  dsimp only at h₃
  linarith [log_two]

lemma bound_lift_log {r : ℕ} (hr : 4 ≤ r) :
    Real.log (boundR r * (6:ℝ)^(r^2/80+1)) ≤
      ((smallRate + 3/80) * (r:ℝ)^2 + 33*r) * Real.log 2 := by
  rw [Real.log_mul (bound_pos _).ne' (by positivity),Real.log_pow]
  push_cast
  have h₀ : 4 ≤ (r:ℝ) := by exact_mod_cast hr
  have h₁ : (((r^2/80:ℕ):ℝ)) * 80 ≤ (r:ℝ)^2 := by exact_mod_cast Nat.div_mul_le_self (r^2) 80
  have h₂ := mul_le_mul_of_nonneg_left log_six
    (show 0 ≤ ((r^2/80:ℕ):ℝ) + 1 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₀ log_two.le
  have h₄ := mul_le_mul_of_nonneg_right h₁ log_two.le
  linarith [bound_log hr,log_two]

end OscillatingBox

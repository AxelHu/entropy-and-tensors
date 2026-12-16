import ProductFlags.Exact

/-! The reciprocal cost on a plateau, including a cutoff between powers of two. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

noncomputable section

def reward (D n : ℕ) : ℝ := (D : ℝ) / n - 2

theorem reward_low (n : ℕ) (hn : 1 ≤ n) : reward (2*n) n = 0 := by
  unfold reward
  push_cast
  have he : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem reward_high (n : ℕ) (hn : 1 ≤ n) : reward n n = -1 := by
  have he : (n : ℝ) ≠ 0 := by positivity
  rw [reward,div_self he]
  norm_num

private theorem small_run {a b D : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2*a) (hd : 2*a ≤ D) :
    reward D b - reward D a ≤ optimum reward (-1) b - optimum reward (-1) a := by
  have h₀ := block_band a ha
  have h₁ := block_twice ha
  have la : (0 : ℝ) < a := by exact_mod_cast ha
  have lb : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
  have hc : (a : ℝ) ≤ b := by exact_mod_cast hab
  have he : (b : ℝ) ≤ 2*a := by exact_mod_cast hb
  have hf : 2*(a : ℝ) ≤ D := by exact_mod_cast hd
  unfold optimum reward
  by_cases hi : b < block a
  · have t := same_block hab hi
    have s : block b = block a := by unfold block; rw [t]
    have hg : (block a : ℝ) ≤ D := by exact_mod_cast h₀.2.trans hd
    rw [s,t]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hg)]
  · have t := Nat.log_mono_right (b := 2) hb
    rw [h₁.2] at t
    have l : Nat.log 2 b = Nat.log 2 a + 1 := by
      have hu := Nat.log_mono_right (b := 2) (not_lt.mp hi)
      rw [block, Nat.log_pow (by norm_num)] at hu
      omega
    have s : block b = 2*block a := by
      unfold block
      rw [l,pow_succ _ (Nat.log 2 a + 1),mul_comm]
    have hg : (a : ℝ) ≤ block a := by exact_mod_cast h₀.1.le
    rw [s,l]
    push_cast
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hf),
      mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr he)]

theorem mean_run (a b D : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hd : 2*a ≤ D) (hb : b ≤ D) :
    reward D b - reward D a ≤ optimum reward (-1) b - optimum reward (-1) a := by
  by_cases hi : b ≤ 2*a
  · exact small_run ha hab hi hd
  have e := block_twice ha
  have ds : optimum reward (-1) (2*a) = optimum reward (-1) a - 1 := by
    have pa : 0 < (a : ℝ) := by exact_mod_cast ha
    unfold optimum reward
    rw [e.1,e.2]
    push_cast
    field_simp
    ring
  let C := max (2*(2*a)) b
  have aux := mean_run (2*a) b C (by omega) (by omega) (le_max_left ..) (le_max_right ..)
  rw [ds] at aux
  suffices goal : reward D b - reward D a ≤ reward C b - reward C (2*a) - 1 by linarith
  have pa : 0 < (a : ℝ) := by exact_mod_cast ha
  have pb : 0 < (b : ℝ) := by exact_mod_cast ha.trans hab
  have hc : 2*(a : ℝ) ≤ b := by exact_mod_cast (not_le.mp hi).le
  have he : (b : ℝ) ≤ D := by exact_mod_cast hb
  have f := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (show (a:ℝ) ≤ b by linarith))
  unfold reward C
  rcases le_total (2*(2*a)) b with g|g
  · rw [max_eq_right g]
    push_cast
    field_simp
    nlinarith only [f,mul_nonneg pb.le (sub_nonneg.mpr hc)]
  · rw [max_eq_left g]
    push_cast
    field_simp
    nlinarith only [f,sq_nonneg ((b:ℝ)-2*a)]
termination_by b - a
decreasing_by omega

theorem mean {d : ℕ → ℕ} (h : Schedule d) {N : ℕ} (hn : 1 ≤ N) :
    total reward d N ≤ total reward block N :=
  beats h _ (-1) reward_low reward_high mean_run hn
end

end ProductFlags

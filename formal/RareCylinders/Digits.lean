import RareCylinders.Planar

/-! One-step upper and lower estimates directly for the analytic observable. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

theorem round_down {r z : ℝ} {d : ℕ} (hr : 0 < r) (hu : r ≤ 1/2)
    (hd : 1 ≤ d) (h : z ≤ r^d+r^d) : z ≤ r^(d-1) := by
  have eq : r^d = r^(d-1)*r := by rw [← pow_succ, Nat.sub_add_cancel hd]
  linarith only [h,eq,mul_le_mul_of_nonneg_left hu (pow_nonneg hr.le (d-1))]

theorem decrease {r : ℝ} {m k s : ℕ} {p : ℝ × ℝ} (hr : 0 < r) (hu : r ≤ 1/2)
    (hm : 2 ≤ m) (hp : square p) (hs : value m p ≤ r^s)
    (hk : s+1 ≤ k) :
    value m (runA m r k (pulse m r p)) ≤ r^(m*(k+1+s)-1) := by
  have hp' := range_pulse hp m hr hu
  have ha := range_A hp' m k hr (by linarith)
  have he : 1 ≤ m*(k+1+s) := by exact Nat.mul_pos (by omega) (by omega)
  refine round_down hr hu he ((range_value m ha).2.trans (add_le_add ?_ ?_))
  · apply pow_le_pow_left₀ ha.1 _ m |>.trans
      (show (r^(k+1+s))^m ≤ r^(m*(k+1+s)) from by rw [Nat.mul_comm m, pow_mul])
    simp only [runA,pulse]
    rw [pow_add,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hr.le) (pow_nonneg hr.le _)
  · have e : m*(k+1+s) ≤ 2*m*k := by
      linarith only [Nat.mul_le_mul_left m hk]
    exact (mul_le_of_le_one_right (pow_nonneg hr.le _) hp'.2.2.2).trans
      (pow_le_pow_of_le_one hr.le (by linarith) e)

theorem increase {r : ℝ} {m k t : ℕ} {p : ℝ × ℝ} (hr : 0 < r) (hu : r ≤ 1/2)
    (hp : square p) (ht : r^t ≤ value m p) :
    r^(m*(k+1+t)+1) ≤ value m (runA m r k (pulse m r p)) := by
  have ha := range_A (range_pulse hp m hr hu) m k hr (by linarith)
  have h : r^(m*(k+1+t)) ≤ (runA m r k (pulse m r p)).1^m := by
    rw [Nat.mul_comm m, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    simp only [runA,pulse]
    rw [pow_add,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hr.le) (pow_nonneg hr.le _)
  rw [pow_succ]
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg hr.le _)).trans ?_
  linarith only [h,(range_value m ha).1,ha.2.2.1]

end RareCylinders

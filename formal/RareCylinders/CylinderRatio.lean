import RareCylinders.Context

/-! A finite whole-subcylinder bound, uniform on the full unit square. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

theorem tail_upper {m l : ℕ} {r : ℝ} (hr : 0 < r) (hu : r ≤ 1/2)
    (hl : 1 ≤ m*l) {x : ℝ × ℝ} (hx : square x) :
    value m (runA m r l x) ≤ r^(m*l-1) := by
  refine round_down hr hu hl ((range_value m (range_A hx m l hr (by linarith))).2.trans ?_)
  simp only [runA]
  apply add_le_add
  · rw [mul_pow,Nat.mul_comm m l,pow_mul]
    exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hr.le _) _)
      (pow_le_one₀ hx.1 hx.2.1)
  · exact (mul_le_of_le_one_right (pow_nonneg hr.le _) hx.2.2.2).trans
      (pow_le_pow_of_le_one hr.le (by linarith) (by rw [mul_assoc];omega))

theorem cylinder_ratio {m l q d : ℕ} {r : ℝ} (hm : 2 ≤ m)
    (hr : 0 < r) (hu : r ≤ 1/2) (k : ℕ → ℕ) (hd : d+4 ≤ m*l)
    (hk : m*l+1 ≤ k 0) (jump : ∀ i < q, 2*m*k i ≤ k (i+1))
    {x : ℝ × ℝ} (hx : square x) :
    value m (compose m r k (runA m r l x) q) ≤
    r^(m^q*d+2)*value m (compose m r k (0,1/2) q) := by
  have hz : square (0,1/2) := by norm_num [square]
  have hp : square (runA m r l x) := range_A hx m l hr (by linarith)
  have ht : r^1 ≤ value m (0,1/2) := by
    have hm' : m ≠ 0 := by omega
    simpa [value,zero_pow hm'] using hu
  have hs := tail_upper hr hu (show 1 ≤ m*l by omega) hx
  obtain ⟨s,t,_,_,hs',ht',_,hw⟩ := iterate_margin (d:=d) hm hr hu k hp hz
    hs ht (by omega) (by omega) q jump
  have he : m^q*d+2+t ≤ s := by omega
  calc
    _ ≤ r^s := hs'
    _ ≤ r^(m^q*d+2+t) := pow_le_pow_of_le_one hr.le (by linarith) he
    _ = _ := pow_add _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)

end RareCylinders

import AnalyticThickness.WeightedTail

/-! Monomial coordinates for the Newton polynomial. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section
namespace Newton

def point (i n : ℕ) : ℂ := if i = n then 1 else 0

def monomial (t d : ℕ → ℂ) (h i : ℕ) := applyAt t (point i) d h 0

theorem diff_expansion (t a : ℕ → ℂ) {j h n : ℕ} (hj : n+j < h) :
    diff t a j n = ∑ i ∈ range h, diff t (point i) j n * a i := by
  induction j generalizing n with
  | zero =>
    simp [diff,point,ite_mul,show n < h by omega]
  | succ j ih =>
    rw [diff, ih (n := n+1) (by omega), ih (n := n) (by omega),mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have p : diff t (point i) (j+1) n =
      diff t (point i) j (n+1) - t j * diff t (point i) j n := rfl
    rw [p]
    ring

theorem expansion (t a d : ℕ → ℂ) (h : ℕ) :
    applyAt t a d h 0 = ∑ i ∈ range h, monomial t d h i * a i := by
  unfold monomial applyAt
  simp_rw [sum_mul]
  rw [sum_comm (s := range h) (t := range h)]
  apply sum_congr rfl
  intro i hi
  rw [diff_expansion t a (show 0+i < h by simpa using hi),mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc]

def direction (z : ℂ) := (‖z‖ : ℂ) / z

theorem direction_le (z : ℂ) : ‖direction z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [direction,hz]
  rw [direction,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

theorem direction_eq (z : ℂ) : z * direction z = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [direction,mul_comm,div_mul_cancel₀ _ hz]

end Newton
end

end AnalyticThickness

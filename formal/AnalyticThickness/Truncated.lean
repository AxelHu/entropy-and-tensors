import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Charging a large drop to a one-sided potential. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section

/-- Keep only the excess above the preceding threshold plus one step. -/
def reserve (B U x : ℝ) := max (x - U - B) 0

/-- A jump which starts high is fully paid, even if it crosses several thresholds. -/
theorem charge_step {B U V x y z u : ℝ}
    (b : 0 ≤ B) (hy : 0 ≤ y) (hz : x ≤ z)
    (gap : 2 * (U + B) ≤ V) (hu : 0 ≤ u) (step : y - x ≤ B - u) :
    (if V ≤ x then u else 0) ≤
      (if U ≤ z then 2*B else 0) + 2*(reserve B U x - reserve B U y) := by
  have mx : 0 ≤ reserve B U x := le_max_right _ _
  have lx : x - U - B ≤ reserve B U x := le_max_left _ _
  by_cases p : U ≤ z
  · rw [if_pos p]
    by_cases h : y - U - B ≤ 0
    · have he : reserve B U y = 0 := max_eq_right h
      rw [he]
      split
      · linarith
      · linarith
    · have he : reserve B U y = y - U - B := max_eq_left (by linarith)
      rw [he]
      split <;> linarith
  · have he : reserve B U y = 0 := max_eq_right (by linarith)
    rw [if_neg p, he]
    split
    · linarith
    · linarith

def weight (N : ℕ) (u : ℕ → ℝ) (d : ℕ → ℝ) (H : ℝ) :=
  ∑ t ∈ range N, if H ≤ d t then u t else 0

theorem charge {B U V : ℝ} (b : 0 ≤ B) (u0 : 0 ≤ U)
    (gap : 2 * (U + B) ≤ V) {d f z : ℕ → ℝ}
    (N : ℕ) (hu : ∀ t < N, 0 ≤ f t)
    (pos : ∀ t, 0 ≤ d t) (hz : ∀ t, d t ≤ z t)
    (step : ∀ t < N, d (t+1) - d t ≤ B - f t) :
    weight N f d V ≤ weight N (fun _ => 2*B) z U + 2*d 0 := by
  have q := Finset.sum_le_sum (s := range N) (fun t ht =>
    charge_step b (pos (t+1)) (hz t) gap (hu t (mem_range.mp ht)) (step t (mem_range.mp ht)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at q
  have eq : (∑ t ∈ range N, (reserve B U (d t) - reserve B U (d (t+1)))) =
      reserve B U (d 0) - reserve B U (d N) := by
    symm
    exact (sum_range_sub' (fun t => reserve B U (d t)) N).symm
  rw [eq] at q
  have le : reserve B U (d 0) ≤ d 0 := max_le (by linarith) (pos 0)
  have ge : 0 ≤ reserve B U (d N) := le_max_right _ _
  unfold weight
  linarith
end

end AnalyticThickness

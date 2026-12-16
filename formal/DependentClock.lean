import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.Linarith

/-! The deterministic part of the delayed-mass estimate (Section 2). -/
namespace DependentClock

/-- Charge a contribution only when the strictly later contributions
to the same time cell already exceed A/2. -/
noncomputable def charge (A : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => (if A/2 < xs.sum then x else 0) + charge A xs

theorem tail_split (A : ℝ) (ha : 0 ≤ A) (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ charge A xs ∧ xs.sum ≤ charge A xs + A/2 + 1 := by
  induction xs with
  | nil => simp only [charge,List.sum_nil]; constructor <;> linarith
  | cons x xs ih =>
    obtain ⟨hx,hx'⟩ := h x (by simp)
    obtain ⟨hp,hu⟩ := ih (by intro y hy; exact h y (by simp [hy]))
    rw [List.sum_cons,charge]
    split <;> constructor <;> linarith

theorem large_cell (A : ℝ) (ha : 6 ≤ A) (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (big : A < xs.sum) :
    xs.sum ≤ 3*charge A xs := by
  linarith [(tail_split A (by linarith) xs h).2]

/-- Discarding the gap after a charged term leaves a large event
which can be tested on the separate future. -/
theorem after_gap {g A post gap : ℝ} (h : gap ≤ 1+g)
    (ha : 4*(1+g) < A) (hc : A/2 < gap+post) : A/4 < post := by
  linarith

/-- An arbitrary event need not be independent of the slot choices.
A moment bound for the count X at each individual cell is sufficient. -/
theorem clip {X A : ℝ} (ha : 0 < A) :
    (if A < X then X else 0) * A ≤ X^2 := by
  split
  · nlinarith
  · simpa using sq_nonneg X

end DependentClock

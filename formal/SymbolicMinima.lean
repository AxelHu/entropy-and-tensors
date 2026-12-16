import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Depth-free exceptional mass accounting for Section 3.
An atom records a complete path; a test is one new mark on one cell. -/
namespace SymbolicMinima
open Finset

/-- A test charges only atoms in its cell. The cost is controlled by
the total number of new marks along a path, not the depth of the tree. -/
theorem new_marks {I T : Type*} (paths : Finset I) (tests : Finset T)
    (w : I → ℝ) (used lost : T → I → ℝ)
    (cap rate : ℝ) (hr : 0 ≤ rate) (hw : ∀ i ∈ paths, 0 ≤ w i)
    (budget : ∀ i ∈ paths, ∑ t ∈ tests, used t i ≤ cap)
    (bad : ∀ t ∈ tests, ∑ i ∈ paths, lost t i * w i ≤
      rate * ∑ i ∈ paths, used t i * w i) :
    ∑ i ∈ paths, ∑ t ∈ tests, lost t i * w i ≤
      rate * cap * ∑ i ∈ paths, w i := by
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ tests, rate * ∑ i ∈ paths, used t i * w i := sum_le_sum bad
    _ = rate * ∑ i ∈ paths, (∑ t ∈ tests, used t i) * w i := by
      rw [←mul_sum,sum_comm]
      simp only [sum_mul]
    _ ≤ rate * ∑ i ∈ paths, cap * w i :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (budget i hi) (hw i hi))) hr
    _ = _ := by rw [←mul_sum,mul_assoc]

/-- An address discarded at least once is charged, even if several
tests fail on that address. -/
theorem discarded {I T : Type*} (paths : Finset I) (tests : Finset T)
    (w : I → ℝ) (lost : T → I → ℝ) (hw : ∀ i ∈ paths, 0 ≤ w i)
    (hp : ∀ i ∈ paths, ∀ t ∈ tests, 0 ≤ lost t i)
    (bad : I → Prop) [DecidablePred bad]
    (hf : ∀ i ∈ paths, bad i → ∃ t ∈ tests, 1 ≤ lost t i) :
    ∑ i ∈ paths with bad i, w i ≤ ∑ i ∈ paths, ∑ t ∈ tests, lost t i * w i := by
  rw [sum_filter]
  refine sum_le_sum ?_
  intro i hi
  have hn (t : T) (ht : t ∈ tests) := mul_nonneg (hp i hi t ht) (hw i hi)
  split
  · rename_i hb
    obtain ⟨t,ht,hl⟩ := hf i hi hb
    exact (le_mul_of_one_le_left (hw i hi) hl).trans (single_le_sum hn ht)
  · exact sum_nonneg hn

end SymbolicMinima

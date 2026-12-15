import MarkedComplexity.Rows

/-! The distinguished row is dependent, but its square and all higher
tensor powers are separated by the elementary quadratic e₂. -/
namespace MarkedComplexity
open Finset

def support (v : V) : ℕ := ∑ i, (v i).val

def test (v : V) : F :=
  v 0 * (v 1 + v 2 + v 3 + v 4 + v 5) + v 1 * (v 2 + v 3 + v 4 + v 5) +
  v 2 * (v 3 + v 4 + v 5) + v 3 * (v 4 + v 5) + v 4 * v 5

theorem mark_test : test mark = 1 := by decide
theorem rows_test : ∀ j, test (row j) = 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rows_size : ∀ j, support (row j) = 1 ∨ support (row j) = 4 ∨ support (row j) = 5 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem separated : ∀ i j, row i = row j → i = j := by
  decide +kernel

theorem marked_linear :
    mark = ∑ i : Fin 6, row (i.castLE (show 6 ≤ 27 by decide)) := by
  ext i
  simp only [sum_apply, Fin.sum_univ_succ]
  fin_cases i <;> decide

end MarkedComplexity

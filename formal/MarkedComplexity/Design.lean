import MarkedComplexity.Tensor
import Mathlib.Tactic.FinCases

namespace MarkedComplexity
open Finset

def rows : Option J → V
  | none => mark
  | some j => row j

theorem distinct : Function.Injective rows := by
  intro i j h
  cases i <;> cases j
  · rfl
  · have hh := congrArg test h
    simp [rows, mark_test, rows_test] at hh
  · have hh := congrArg test h
    simp [rows, mark_test, rows_test] at hh
  · exact congrArg _ (separated _ _ h)

set_option maxHeartbeats 1000000 in
theorem rows_nonzero : ∀ i, rows i ≠ 0 := by decide +kernel

theorem nonproportional (i j : Option J) (a : F) (h : rows i = a • rows j) : i = j := by
  have hc : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases hc a with rfl|rfl
  · exact (rows_nonzero i (by simpa using h)).elim
  · exact distinct (by simpa using h)

def u : V := ![1,1,1,0,0,0]
def v : V := ![1,0,0,1,1,0]
def w : V := ![0,1,0,1,0,1]

theorem live : read mark u = 1 ∧ read mark v = 1 ∧ read mark w = 1 := by decide

theorem cover :
    ∀ j, read (row j) u = 0 ∨ read (row j) v = 0 ∨ read (row j) w = 0 := by
  decide +kernel

end MarkedComplexity

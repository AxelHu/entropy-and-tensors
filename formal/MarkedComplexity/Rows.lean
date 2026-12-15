import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! A binary design with 27 unmarked rows of sizes one, four and five. -/
namespace MarkedComplexity
open Finset
abbrev F := ZMod 2
abbrev V := Fin 6 → F
abbrev J := Fin 27

def mark : V := ![1,1,1,1,1,1]

def row : J → V :=
  ![![1,0,0,0,0,0], ![0,1,0,0,0,0], ![0,0,1,0,0,0], ![0,0,0,1,0,0],
    ![0,0,0,0,1,0], ![0,0,0,0,0,1], ![1,1,1,1,0,0], ![1,1,1,0,1,0],
    ![1,1,0,1,1,0], ![1,0,1,1,1,0], ![0,1,1,1,1,0], ![1,1,1,0,0,1],
    ![1,1,0,1,0,1], ![1,0,1,1,0,1], ![0,1,1,1,0,1], ![1,1,0,0,1,1],
    ![1,0,1,0,1,1], ![0,1,1,0,1,1], ![1,0,0,1,1,1], ![0,1,0,1,1,1],
    ![0,0,1,1,1,1], ![1,1,1,1,1,0], ![1,1,1,1,0,1], ![1,1,1,0,1,1],
    ![1,1,0,1,1,1], ![1,0,1,1,1,1], ![0,1,1,1,1,1]]

def coeff (j : J) : ZMod 8 := if j.val < 6 then 3 else 1

def bit (z : F) : ZMod 8 := ↑z.val

def read (r x : V) : F :=
  r 0 * x 0 + r 1 * x 1 + r 2 * x 2 + r 3 * x 3 + r 4 * x 4 + r 5 * x 5

lemma read_eq (r x : V) : read r x = ∑ i, r i * x i := by
  simp only [Fin.sum_univ_succ]
  simp [read, add_assoc]

end MarkedComplexity

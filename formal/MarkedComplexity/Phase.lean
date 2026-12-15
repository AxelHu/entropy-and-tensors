import MarkedComplexity.Parity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

namespace MarkedComplexity
open Finset
open scoped BigOperators ComplexConjugate

abbrev Word (n : ℕ) := Fin n → F
abbrev Data (n : ℕ) := Fin n → V
variable {n : ℕ}

def project (r : V) (x : Data n) : Word n := fun i ↦ read r (x i)

def wt (x : Word n) : ZMod 8 := ∑ i, bit (x i)

theorem weight_identity (x : Data n) :
    2 * wt (project mark x) = ∑ j, coeff j * wt (project (row j) x) := by
  unfold wt project
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun j i ↦ coeff j * bit (read (row j) (x i)))]
  exact sum_congr rfl fun i _ ↦ parity _

noncomputable def main (x : Word n) : ℂ := ZMod.stdAddChar (2 * wt x)
noncomputable def tests (j : J) (x : Word n) : ℂ :=
  ZMod.stdAddChar (-(coeff j * wt x))

theorem unit_main (x : Word n) : ‖main x‖ = 1 := AddChar.norm_apply _ _
theorem unit_tests (j : J) (x : Word n) : ‖tests j x‖ = 1 := AddChar.norm_apply _ _

lemma sum_char (f : J → ZMod 8) (s : Finset J) :
    ZMod.stdAddChar (∑ j ∈ s, f j) = ∏ j ∈ s, ZMod.stdAddChar (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem identity (x : Data n) :
    main (project mark x) * (∏ j, tests j (project (row j) x)) = 1 := by
  unfold main tests
  rw [← sum_char, ← AddChar.map_add_eq_mul, sum_neg_distrib,
    weight_identity, add_neg_cancel, AddChar.map_zero_eq_one]

noncomputable def Λ (f : Word n → ℂ) (g : J → Word n → ℂ) : ℂ :=
  𝔼 x : Data n, f (project mark x) * (∏ j, g j (project (row j) x))

theorem average (n : ℕ) : Λ (n := n) main tests = 1 := by
  simp [Λ, identity]

end MarkedComplexity

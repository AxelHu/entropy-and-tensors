import MarkedComplexity.Rows
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

namespace MarkedComplexity
open Finset

/-- Nine evaluations isolate four times the first coordinate. -/
def point : Fin 9 → V :=
  ![![1,1,0,1,1,0], ![1,1,1,0,0,1], ![1,0,1,1,0,1], ![1,1,1,1,0,1],
    ![0,1,0,1,0,0], ![0,1,1,1,0,0], ![0,0,1,0,0,1], ![0,1,0,1,0,1],
    ![0,0,1,0,1,1]]

def sign9 (a : Fin 9) : ℤ := if a.val < 4 then 1 else -1

set_option maxHeartbeats 1000000 in
theorem isolate_four :
    ∀ j, ∑ a, sign9 a * ((read (row j) (point a)).val : ℤ) = if j = 0 then 4 else 0 := by
  decide +kernel

variable {A : Type} [AddCommGroup A]

theorem linear_bit (f : F → A) (b : F) :
    f b - f 0 = (b.val : ℤ) • (f 1 - f 0) := by
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) b with rfl|rfl
  · simp
  · rw [show (1 : F).val = 1 by rfl]
    simp

/-- Valid with arbitrary additive coefficients, including the circle. -/
theorem four (f : J → F → A)
    (h : ∀ x : V, ∑ j, f j (read (row j) x) = ∑ j, f j 0) :
    (4 : ℤ) • (f 0 1 - f 0 0) = 0 := by
  have ht : ∀ x : V, ∑ j, ((read (row j) x).val : ℤ) • (f j 1 - f j 0) = 0 := by
    intro x
    simp_rw [← linear_bit]
    rw [sum_sub_distrib, h, sub_self]
  have hp : ∑ a, sign9 a • (∑ j, ((read (row j) (point a)).val : ℤ) •
      (f j 1 - f j 0)) = 0 := by simp only [ht, smul_zero, sum_const_zero]
  simp only [Finset.smul_sum, ← mul_smul] at hp
  rw [sum_comm] at hp
  simp_rw [← Finset.sum_smul, isolate_four] at hp
  simpa [ite_smul] using hp

set_option maxHeartbeats 2000000 in
theorem cubic_moment : ∀ a b c, ∑ j, row j a * row j b * row j c = 0 := by
  decide +kernel

theorem cube_relation (x y z : V) :
    ∑ j, read (row j) x * read (row j) y * read (row j) z = 0 := by
  simp only [read_eq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ ↦ ?_
  rw [sum_comm]
  refine sum_eq_zero fun c _ ↦ ?_
  calc
    _ = ∑ j, row j a * row j b * row j c * (x c * y b * z a) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [← sum_mul, cubic_moment, zero_mul]

end MarkedComplexity

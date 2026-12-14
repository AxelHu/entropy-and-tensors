import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FieldSimp

/-! Squaring a character sum by differences on an arbitrary finite group. -/
noncomputable section
namespace QuadraticTPP
variable {V : Type*} [Group V] (f : V → ℂ)

def rad : Subgroup V where
  carrier := {x | ∀ y, f (y*x) = f y}
  one_mem' := by intro y; simp
  mul_mem' := by
    intro x y hx hy z
    rw [← mul_assoc, hy, hx]
  inv_mem' := by
    intro x hx y
    exact (hx (y*x⁻¹)).symm.trans (by simp)

lemma period [Fintype V] (h : (∑ y, f y) ≠ 0) {x : V} {c : ℂ}
    (e : ∀ y, f (y*x) = f y * c) : x ∈ rad f := by
  have eq : (∑ y, f y) * c = (∑ y, f y) * 1 := by
    simp_rw [Finset.sum_mul, ← e, mul_one]
    exact Equiv.sum_comp (Equiv.mulRight x) f
  have hh := mul_left_cancel₀ h eq
  intro y
  rw [e, hh, mul_one]

/-- The third multiplicative difference vanishes. -/
def quadratic : Prop :=
  ∀ z y x, f (z*y*x) * f z * f y * f x = f (z*y) * f (z*x) * f (y*x)

lemma correlation [Fintype V] (h0 : ∀ y, f y ≠ 0) (hq : quadratic f)
    (h : (∑ y, f y) ≠ 0) {x : V}
    (hc : (∑ y, f (y*x) * (f y)⁻¹) ≠ 0) : x ∈ rad f := by
  apply period f h (c := f x)
  intro z
  apply mul_right_cancel₀ hc
  rw [Finset.mul_sum, Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft z) (fun y => f z * f x * (f (y*x) * (f y)⁻¹))]
  apply Finset.sum_congr rfl
  intro y _
  change f (z*x) * (f (y*x) * (f y)⁻¹) =
    f z * f x * (f (z*y*x) * (f (z*y))⁻¹)
  field_simp [h0]
  convert (hq z y x).symm using 1 <;> ac_rfl

end QuadraticTPP

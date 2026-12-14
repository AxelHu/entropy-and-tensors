import QuadraticTPP.Phase
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

namespace QuadraticTPP

variable {V : Type*} [Group V] [Fintype V] (f : V → ℂ)

lemma square (h0 : ∀ y, f y ≠ 0) (hq : quadratic f)
    (h : (∑ y, f y) ≠ 0) :
    (∑ x, f x) * (∑ y, (f y)⁻¹) = (Nat.card V : ℂ) * Nat.card (rad f) := by
  classical
  calc
    _ = ∑ y, ∑ x, f (y*x) * (f y)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_mul]
      exact congrArg (· * (f y)⁻¹) (Equiv.sum_comp (Equiv.mulLeft y) f).symm
    _ = ∑ x : V, if x ∈ rad f then (Nat.card V : ℂ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs with hx
      · simp [show ∀ y, f (y*x) = f y from hx, h0, Nat.card_eq_fintype_card]
      · exact of_not_not fun hn => hx (correlation f h0 hq h hn)
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]

end QuadraticTPP

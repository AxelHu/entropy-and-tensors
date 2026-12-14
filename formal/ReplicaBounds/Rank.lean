import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
An even-sized family of parity columns with pairwise product one
off the diagonal needs strictly more rows than columns.
-/
namespace ReplicaBounds
open Finset

abbrev Bit := ZMod 2

variable {I J : Type*} [Fintype I] [Fintype J]

theorem parity_rank [Nonempty I] (X : I → J → Bit)
    (ev : (Fintype.card J : Bit) = 0)
    (balance : ∀ j, ∑ i, X i j = 0)
    (cross : ∀ j k, j ≠ k → ∑ i, X i j * X i k = 1) :
    Fintype.card J < Fintype.card I := by
  classical
  let f (x : J → Bit) (i : I) := ∑ j, x j * X i j
  have sq : ∀ x : Bit, x*x = x := by decide
  have dot (x : J → Bit) (j : J) :
      ∑ i, f x i * X i j = (∑ k, x k) - x j := by
    have h (k : J) : ∑ i, X i k * X i j = 1 - (if k = j then 1 else 0) := by
      by_cases e : k = j
      · subst k; simp [sq, balance]
      · simp [cross k j e,e]
    unfold f
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,h,mul_sub,mul_one,mul_ite,mul_zero]
    simp [sum_sub_distrib]
  have inj : Function.Injective f := by
    intro x y h
    have e (j : J) : x j - y j = (∑ k, x k) - ∑ k, y k := by
      have q := dot x j
      rw [h, dot] at q
      rw [← sub_eq_zero]
      calc
        _ = ((∑ k, y k) - y j) - ((∑ k, x k) - x j) := by abel
        _ = 0 := sub_eq_zero.mpr q
    have zero : (∑ k, x k) - ∑ k, y k = 0 := by
      rw [← sum_sub_distrib]; simp_rw [e]; simp [nsmul_eq_mul,ev]
    exact funext fun j => sub_eq_zero.mp ((e j).trans zero)
  have ns : ¬ Function.Surjective f := by
    let i₀ : I := Classical.arbitrary I
    intro h
    obtain ⟨x,hx⟩ := h (fun i => if i = i₀ then 1 else 0)
    have a : ∑ i, f x i = 0 := by
      unfold f; rw [sum_comm]; simp_rw [← mul_sum, balance]; simp
    rw [hx] at a; simp at a
  have h := Fintype.card_lt_of_injective_not_surjective f inj ns
  simp only [Fintype.card_fun,Bit,ZMod.card] at h
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h

end ReplicaBounds

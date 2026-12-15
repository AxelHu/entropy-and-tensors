import ValuedHulls.Rich
import Mathlib.Tactic.Ring

/-! A deletion bound for binomial tails and its affine normalization. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

namespace Pivot

lemma delete_choose (n d q : ℕ) :
    n.choose (d+1) ≤ (n-q).choose (d+1) + q * (n-1).choose d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul]
    by_cases h : q < n
    · have he : n - q = (n - q.succ).succ := by omega
      rw [he,Nat.choose_succ_succ] at ih
      have hle := Nat.choose_le_choose d (show n - q.succ ≤ n-1 by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega
    have he : n - q = n - q.succ := by omega
    rw [he] at ih
    simp only [Nat.succ_eq_add_one] at *
    omega

lemma union_choose (n d q : ℕ) :
    n * n.choose d ≤ n * (n-q).choose d + q * d * n.choose d := by
  cases d with
  | zero => simp
  | succ d =>
    cases n with
    | zero => simp
    | succ n =>
      have h := Nat.mul_le_mul_left n.succ (delete_choose n.succ d q)
      simp only [Nat.succ_eq_add_one] at h ⊢
      rw [mul_add,show n+1 - 1 = n by rfl,mul_left_comm _ q,
        Nat.add_one_mul_choose_eq] at h
      rw [show q * ((n+1).choose (d+1) * (d+1)) = q * (d+1) * (n+1).choose (d+1)
        by ring] at h
      exact h

lemma affine_bound (n d q N R L : ℕ)
    (hN : (n+1).choose (d+1) = N)
    (hR : (n+1) * (n-q).choose d ≤ R * (d+1))
    (hL : L + R ≤ N) :
    n * L ≤ q * d * N := by
  have he : (n+1) * n.choose d = N * (d+1) := by
    rw [← hN]
    exact Nat.add_one_mul_choose_eq _ _
  have hs : n * (N * (d+1)) ≤ n * (R * (d+1)) + q * d * (N * (d+1)) := by
    rw [← he, mul_left_comm]
    apply (Nat.mul_le_mul_left _ (union_choose n d q)).trans
    rw [mul_add,mul_left_comm _ n,mul_left_comm _ (q*d)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left n hR) _
  have hm : n * (L * (d+1)) ≤ q * d * (N * (d+1)) := by
    have hb := Nat.mul_le_mul_left n (Nat.mul_le_mul_right (d+1) hL)
    rw [add_mul,mul_add] at hb
    omega
  rw [← mul_assoc,← mul_assoc (q*d)] at hm
  exact Nat.le_of_mul_le_mul_right hm (Nat.succ_pos _)

lemma rescale (n d l a N : ℕ) (hd : 0 < d) (ha : a ≤ n + 1)
    (hb : n * l ≤ (a - d) * d * N) (hn : 0 < n) :
    (n+1) * l ≤ a * d * N := by
  have hx : (n+1) * (a - d) ≤ n * a := by
    by_cases he : a < d
    · rw [Nat.sub_eq_zero_of_le he.le,mul_zero]; exact Nat.zero_le _
    rw [Nat.mul_sub,Nat.succ_mul]
    have h := Nat.mul_le_mul_left (n+1) hd
    omega
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ hb).trans
  simpa only [mul_assoc] using Nat.mul_le_mul_right N (Nat.mul_le_mul_right d hx)

end Pivot

end ValuedHulls

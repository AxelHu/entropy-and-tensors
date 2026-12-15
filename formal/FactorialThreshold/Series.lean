import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace FactorialThreshold
open scoped Classical
variable {x w e b : ℝ} {h : ℕ}


def terms (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => terms x n + x^(n+1)

lemma terms_ge (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1) (n : ℕ) :
    n*w^n ≤ terms x n := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms,Nat.cast_succ]
    have hu := pow_le_pow_left₀ hw hwx (n+1)
    have hv : w^(n+1) ≤ w^n := pow_le_pow_of_le_one hw (hwx.trans hx) (Nat.le_succ n)
    nlinarith only [ih,hu,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma terms_le (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    terms x n ≤ n := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms,Nat.cast_succ]
    exact add_le_add ih (pow_le_one₀ hx hx')

lemma terms_first (hx : 0 ≤ x) (hh : 0 < h) : x ≤ terms x h := by
  induction h,hh using Nat.le_induction with
  | base => simp [terms]
  | succ n _ ih =>
    rw [terms]
    exact le_add_of_le_of_nonneg ih (pow_nonneg hx _)

lemma terms_geom (x : ℝ) (n : ℕ) :
    (1-x)*(1+terms x n) = 1-x^(n+1) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms,pow_succ x (n+1)]
    nlinarith only [ih]


end FactorialThreshold
end

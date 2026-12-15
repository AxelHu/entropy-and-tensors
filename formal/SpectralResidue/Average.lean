import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators ComplexConjugate
/-! Finite-mean estimates, including normalized character cancellation. -/
namespace SpectralResidue
open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma mean_bound [Nonempty X] {f : X → ℂ} {b : ℝ} (h : ∀ x, ‖f x‖ ≤ b) :
    ‖𝔼 x, f x‖ ≤ b :=
  (RCLike.norm_expect_le (K := ℂ)).trans <| expect_le univ_nonempty fun x _ ↦ h x

lemma first_cs [Nonempty X] (a f : X → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) :
    ‖𝔼 x, a x * f x‖ ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  have h : ‖𝔼 x, a x * f x‖ ≤ 𝔼 x, ‖f x‖ := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans <| expect_le_expect fun x _ ↦ ?_
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha x)
  have c := expect_mul_sq_le_sq_mul_sq univ (fun _ : X ↦ (1 : ℝ)) (fun x ↦ ‖f x‖)
  simp only [one_mul, one_pow, Fintype.expect_const] at c
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans c

lemma normSq_pair (f : X → ℂ) :
    ((‖𝔼 x, f x‖ ^ 2 : ℝ) : ℂ) = 𝔼 x, 𝔼 y, f x * conj (f y) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, ← Fintype.expect_mul_expect]
  simp [Fintype.expect_eq_sum_div_card, map_sum]

lemma sq_average_control [Nonempty X] (f : X → ℂ) {b : ℝ}
    (h : ‖(𝔼 x, ((‖f x‖ ^ 2 : ℝ) : ℂ))‖ ≤ b) :
    𝔼 x, ‖f x‖ ^ 2 ≤ b := by
  rw [← Complex.ofReal_expect, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (expect_nonneg fun x _ ↦ sq_nonneg _)] at h
  exact h

end SpectralResidue

import DiagonalOverlap.Triangle
import DiagonalOverlap.Backward
import Mathlib.Tactic.FieldSimp

/-! Backward occupation estimate for a disjoint sample. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  {m n : ℕ} [NeZero n] (μ : I → Law A) (S : Candidate m n → Finset I)
  (Z : Candidate m n → (I → A) → ℝ)

/-- The variance occupation lemma on a finite band. 'S j' denotes the
coordinates to refresh for the raw candidate, not a sampled set of blocks.
The pathwise bounds concern an independent test block at each possible
future scale. The conclusion instead uses the realized common history,
with only one candidate from every other chunk. -/
theorem band_moments (d c C : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hz : ∀ j w, 0 ≤ Z j w) (hu : ∀ j w, Z j w ≤ d)
    (adapted : ∀ i j, later i j → ∀ w z, Z i (refresh (S j) w z) = Z i w)
    (lower : ∀ w, c * n / 2 ≤ pathTotal μ S Z w)
    (upper : ∀ w, pathTotal μ S Z w ≤ C * n) :
    c/4 ≤ mean (bandLaw m n (joint μ)) (band Z) ∧
    mean (bandLaw m n (joint μ)) (fun x => (band Z x)^2) ≤ d*C/2 + 2*C^2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨hl,hr⟩ := first_bounds μ S Z _ _ lower upper
  have hs := backward_pairs μ S Z later hz adapted _ (mul_nonneg hc hn.le) upper
  constructor
  · rw [band_first]
    calc
      _ = (2 * (n : ℝ))⁻¹ * (c * n / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  · refine (band_square_le (joint μ) Z d hz hu).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hd)
      (show (0 : ℝ) ≤ (2 * (n : ℝ))⁻¹ by positivity)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
      (sq_nonneg ((n : ℝ)⁻¹))) (show (0 : ℝ) ≤ 2 by norm_num)
    refine (add_le_add h1 h2).trans ?_
    exact le_of_eq (by field_simp)

end DiagonalOverlap

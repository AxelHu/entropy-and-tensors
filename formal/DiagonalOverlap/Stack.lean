import DiagonalOverlap.Mean
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! Stacking arbitrarily dependent bands by a uniform second moment. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (μ : Law Ω)

lemma restricted_square (Y : Ω → ℝ) (E : Finset Ω) :
    (∑ w ∈ E, μ.p w * Y w)^2 ≤ μ.mass E * mean μ (fun w => (Y w)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq E (fun w => Real.sqrt (μ.p w))
    (fun w => Real.sqrt (μ.p w) * Y w)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (μ.nn _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun w _ _ => mul_nonneg (μ.nn _) (sq_nonneg _)))
    (sum_nonneg (fun w _ => μ.nn w)))

def large (Y : Ω → ℝ) (a : ℝ) := univ.filter (fun w => a / 2 ≤ Y w)

theorem threshold (Y : Ω → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hl : a ≤ mean μ Y) (hu : mean μ (fun w => (Y w)^2) ≤ b) :
    a^2/(4*b) ≤ μ.mass (large Y a) := by
  have he : a/2 ≤ ∑ w ∈ large Y a, μ.p w * Y w := by
    have h : a ≤ mean μ (fun w => a/2 + if a/2 ≤ Y w then Y w else 0) := by
      refine hl.trans (mean_mono μ (fun w => ?_))
      split <;> linarith
    rw [mean_add, mean_const] at h
    simp only [large, sum_filter, mean, mul_ite, mul_zero] at h ⊢
    linarith
  have hh : (a/2)^2 ≤ μ.mass (large Y a) * b :=
    (pow_le_pow_left₀ (by positivity) he 2).trans
      ((restricted_square μ Y _).trans (mul_le_mul_of_nonneg_left hu
        (sum_nonneg (fun w _ => μ.nn w))))
  apply (div_le_iff₀ (by positivity : 0 < 4*b)).2
  linarith

def stack (X : ι → Ω → ℝ) (w : Ω) := ∑ i, X i w

theorem stack_bounds (X : ι → Ω → ℝ) {c C : ℝ}
    (hl : ∀ i, c ≤ mean μ (X i)) (hu : ∀ i, mean μ (fun w => (X i w)^2) ≤ C) :
    Fintype.card ι * c ≤ mean μ (stack X) ∧
      mean μ (fun w => (stack X w)^2) ≤ (Fintype.card ι : ℝ)^2 * C := by
  constructor
  · unfold stack
    rw [mean_sum]
    simpa using (sum_le_sum (s := univ) (fun i _ => hl i))
  · have h (w : Ω) : (stack X w)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, (X i w)^2 := by
      simpa [stack] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ))
        (fun i => X i w)
    refine (mean_mono μ h).trans ?_
    rw [mean_left, mean_sum, sq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using (sum_le_sum (s := univ) (fun i _ => hu i))

/-- The number of bands may depend on the desired summand size.
The lower probability of success does not. -/
theorem stack_large [Nonempty ι] (X : ι → Ω → ℝ) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 < C)
    (hl : ∀ i, c ≤ mean μ (X i)) (hu : ∀ i, mean μ (fun w => (X i w)^2) ≤ C) :
    c^2/(4*C) ≤ μ.mass (large (stack X) (Fintype.card ι * c)) := by
  obtain ⟨h1,h2⟩ := stack_bounds μ X hl hu
  have hi : (0 : ℝ) < Fintype.card ι := by positivity
  refine le_trans ?_ (threshold μ _ (by positivity) (by positivity) h1 h2)
  exact le_of_eq (by field_simp)

end DiagonalOverlap

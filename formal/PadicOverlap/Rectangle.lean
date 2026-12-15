import PadicOverlap.Denominator

/-! A rectangle of collisions costs at most a square root of the two marginal masses. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {Ω K Z : Type*} [Fintype Ω] [Fintype Z]
  (μ : Law Ω) (k : Ω → K) (d : Ω → Z)

def fee (E F : Finset Ω) (x : Ω) :=
  if x ∈ E then μ.mass (F ∩ cell k x) else 0

lemma fee_nn (E F : Finset Ω) (x : Ω) : 0 ≤ μ.fee k E F x := by
  unfold fee
  split
  · apply mass_nn
  · exact le_rfl

lemma rectangle (E F : Finset Ω) :
    (∑ x, μ.p x * Real.sqrt (μ.fee k E F x / μ.mass (cell (finer k d) x))) ≤
    Real.sqrt (Fintype.card Z : ℝ) * Real.sqrt (μ.mass E * μ.mass F) := by
  let f (x : Ω) := if x ∈ E then μ.p x else 0
  let g (x : Ω) := μ.p x / μ.mass (cell (finer k d) x) * μ.mass (F ∩ cell k x)
  have hf (x) : 0 ≤ f x := by unfold f; split; exact μ.nn x; exact le_rfl
  have hg (x) : 0 ≤ g x :=
    mul_nonneg (div_nonneg (μ.nn x) (μ.mass_nn _)) (μ.mass_nn _)
  calc
    _ = ∑ x, Real.sqrt (f x) * Real.sqrt (g x) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ E
      · simp only [f, g, fee, if_pos hx]
        rw [← Real.sqrt_mul (μ.nn x)]
        conv_lhs => lhs; rw [← Real.sqrt_sq (μ.nn x)]
        rw [← Real.sqrt_mul (sq_nonneg _)]
        congr 1
        ring
      · simp [f, fee, hx]
    _ ≤ Real.sqrt (∑ x, f x) * Real.sqrt (∑ x, g x) :=
      Real.sum_sqrt_mul_sqrt_le _ hf hg
    _ ≤ Real.sqrt (μ.mass E) * Real.sqrt (μ.mass F * Fintype.card Z) := by
      have fs : ∑ x, f x = μ.mass E := by simp [f, mass]
      rw [fs]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (μ.normalized_sum k d F)) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (μ.mass_nn F), Real.sqrt_mul (μ.mass_nn E)]; ring

end Law

end PadicOverlap

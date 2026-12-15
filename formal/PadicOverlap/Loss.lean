import PadicOverlap.Digits

/-! The full multiscale digit overlap bound, allowing pairwise negative correlation. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {Ω Y G ι : Type*} [Fintype Ω] [Fintype ι] [Fintype G] [AddCommGroup G]
  (μ : Law Ω) (F : Ω → Y) (d guess : ℕ → Ω → ι → G)

def coeff (ι G : Type*) [Fintype ι] [Fintype G] : ℝ :=
  8 * Real.sqrt (Fintype.card (ι → G) : ℝ)

/-- For each digit, sums and guesses are determined by the observation and lower digits.
Only simultaneous prediction errors can contribute to information loss. -/
theorem digit_loss (n : ℕ)
    (determines : Function.Injective (hist F d n))
    (sum_known : ∀ t < n, ∀ x y, hist F d t x = hist F d t y →
      ∑ i, d t x i = ∑ i, d t y i)
    (causal : ∀ t < n, ∀ x y, hist F d t x = hist F d t y → guess t x = guess t y)
    (sep : ∀ t < n, μ.Apart (misses d guess t)) :
    μ.H id - μ.H F ≤
      coeff ι G * ∑ t ∈ range n, ∑ i, ∑ j,
        pair (fun a => μ.mass (misses d guess t a)) i j := by
  have hstart : μ.H (hist F d 0) = μ.H F := by
    refine μ.H_congr fun x y => ?_
    simp [hist_eq]
  let f (j : ℕ) := μ.H (hist F d j)
  calc
    _ = ∑ t ∈ range n, (f (t+1) - f t) := by
      rw [sum_range_sub]
      exact congrArg₂ (· - ·) (μ.H_inj determines).symm hstart.symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have ht' := mem_range.mp ht
      have hf : f (t+1) = μ.H (finer (hist F d t) (d t)) :=
        μ.H_congr (hist_succ F d t)
      rw [hf]
      exact μ.one_step (hist F d t) _ _ (sep t ht')
        (collision F d guess t (sum_known t ht') (causal t ht'))

end Law

end PadicOverlap

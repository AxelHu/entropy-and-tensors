import SimilarityDimension.Transport
import SimilarityDimension.Discrepancy

/-! Uniform entropy price of any additional precision, independent of its initial depth. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Real

theorem increment {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (t b : ℝ), 0 ≤ b → t+b ≤ n * D.low →
      D.depthH (t+b) n ≤ D.depthH t n + (D.dim+ε)*b + C := by
  let d : ℝ := finrank ℝ E
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let δ := ε*D.chi/(d+1)
  have hp : 0 < δ := div_pos (mul_pos he D.chi_pos) (by positivity)
  let C := (D.dim+ε)*D.chi + (D.toll+D.loose) +
    d * (power D.μ D.step / δ + D.chi + log (2*d+3))
  refine ⟨|C|,abs_nonneg _,fun n t b hb ht => ?_⟩
  obtain ⟨m,hm⟩ := D.round_clock hb
  have hm' : (m:ℝ)*D.chi ≤ b+D.chi := by linarith [(abs_le.mp hm).2]
  have h₁ := mul_le_mul_of_nonneg_left hm' (add_nonneg D.dim_nn he.le)
  have h₂ : d*δ ≤ ε*D.chi := by
    have h := div_mul_cancel₀ (ε*D.chi) (show d+1 ≠ 0 by positivity)
    change δ * (d+1) = _ at h
    linarith
  have h₃ := D.clock_le hm
  have h₄ := mul_le_mul_of_nonneg_left (h₃.trans
    (add_le_add (D.drift_le hp m) le_rfl)) hd
  refine le_trans (D.lift_increment m ht) (le_trans ?_ (add_le_add le_rfl (le_abs_self C)))
  rw [←D.dim_chi]
  dsimp only [C]
  change D.depthH t n + _ + _ + d * _ ≤ _
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) m)]

end SIFS

end SimilarityDimension

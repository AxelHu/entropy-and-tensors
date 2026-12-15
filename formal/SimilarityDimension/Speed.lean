import SimilarityDimension.Clock

/-! Fixed notational choices for maximal and minimal log contraction. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

def low := D.step_bounds.choose
def high := D.step_bounds.choose_spec.choose

lemma low_pos : 0 < D.low := D.step_bounds.choose_spec.choose_spec.1
lemma steps (a : A) : D.low ≤ D.step a ∧ D.step a ≤ D.high :=
  D.step_bounds.choose_spec.choose_spec.2 a

lemma low_high : D.low ≤ D.high := by
  obtain ⟨a⟩ := D.letters
  exact (D.steps a).1.trans (D.steps a).2

lemma high_pos : 0 < D.high := D.low_pos.trans_le D.low_high
lemma low_le (w : W A n) : (n:ℝ)*D.low ≤ D.ell w := (D.ell_bounds D.steps w).1
lemma le_high (w : W A n) : D.ell w ≤ (n:ℝ)*D.high := (D.ell_bounds D.steps w).2

lemma low_chi : D.low ≤ D.chi := by
  have h := mean_mono D.μ fun a => (D.steps a).1
  simpa only [mean_const] using h

lemma chi_high : D.chi ≤ D.high := by
  have h := mean_mono D.μ fun a => (D.steps a).2
  simpa only [mean_const] using h

end SIFS

end SimilarityDimension

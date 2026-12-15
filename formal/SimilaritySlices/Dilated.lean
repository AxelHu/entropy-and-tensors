import SimilarityDimension.Dimensions

/-! A fixed geometric dilation costs no exponent. -/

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

open Metric MeasureTheory Filter Topology
variable [MeasurableSpace E] [BorelSpace E]

open Real

lemma dilated_lower {a d C : ℝ} (ha : a < D.dim) (h₀ : 0 < a) (hd : 0 < d) (hc : 0 < C) :
    ∀ᵐ z ∂D.measure, ∀ᶠ n : ℕ in atTop,
      D.measure.real (ball z (C * exp (-(n^2*d)))) ≤ exp (-(n^2*(a*d))) := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have hp := h₀.trans hb
  let c := a*d/b
  have hc' : 0 < c := by unfold c; positivity
  have hcd : c < d := (div_lt_iff₀ hp).mpr (by nlinarith)
  filter_upwards [D.lower_square hb' hc'] with z hz
  filter_upwards [hz,small_fixed (log C) (sub_pos.mpr hcd),eventually_ge_atTop (1:ℕ)]
    with n hn hn' hn₁
  have he : b*c = a*d := mul_div_cancel₀ _ hp.ne'
  rw [he] at hn
  refine le_trans (measureReal_mono (ball_subset_ball ?_)) hn
  rw [← exp_log hc,←exp_add,exp_le_exp]
  have hi : (n:ℝ) ≤ (n:ℝ)^2 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn₁
    nlinarith
  linarith only [hn',mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hcd.le)]


end SIFS

end SimilarityDimension

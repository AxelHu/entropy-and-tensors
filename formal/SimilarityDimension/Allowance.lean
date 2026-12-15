import SimilarityDimension.Metered
import DiagonalDimension.SmallTerms

/-! Uniform small charges at the initial scale and at the ends of the testing band. -/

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

open Filter Topology

lemma initial_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s g : ℕ,
      (s:ℝ) ≤ n*δ → (g:ℝ) ≤ n*δ →
      C + baseFee E s ≤ n*ε ∧ D.budget n g ≤ n*ε := by
  let u := ((Fintype.card (Entries E):ℝ)+Fintype.card (Axes E)) * log 4
  let z := D.toll+D.viewFee+cellFee E ((finrank ℝ E+1)^2)
  have hu : 0 ≤ u := by unfold u; positivity
  have hh : 0 ≤ D.h := H_ge _ _
  let δ := (ε/4)/(1+u+D.h)
  have hd : 0 < δ := by unfold δ; positivity
  have hp : δ*(1+u+D.h) = ε/4 := div_mul_cancel₀ _ (by positivity)
  have hx : δ*u ≤ ε/4 := by nlinarith
  have hy : δ*D.h ≤ ε/4 := by nlinarith
  have he : 0 < ε/4 := by positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [small_fixed (C+baseFee E 0) he,small_fixed z he,
    D.reading_limit.eventually_const_lt (show D.s-ε/4 < D.s by linarith),
    eventually_gt_atTop (0:ℕ)] with n hc hz hn hn' s g hs hg
  have hsn := (mul_le_mul_of_nonneg_right hs hu).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)))
  have hgn := (mul_le_mul_of_nonneg_right hg hh).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)))
  have hb : baseFee E s = baseFee E 0 + s*u := by
    unfold u baseFee
    push_cast
    ring
  rw [hb]
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hn')] at hn
  unfold z at hz
  unfold budget
  constructor <;> linarith [show 0 < (n:ℝ)*ε by positivity]

lemma choose_width {τ : ℝ} (h : 0 < τ) (b : ℕ) :
    ∃ a : ℝ, 1 ≤ a ∧ (b:ℝ)*exp (-a/2) ≤ τ := by
  let x := ((b:ℝ)+1)/τ
  have hp : 0 < x := by unfold x;positivity
  let a := max 1 (2*log x)
  refine ⟨a,le_max_left _ _,?_⟩
  rw [neg_div,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have hb : x ≤ exp (a/2) := (log_le_iff_le_exp hp).mp
    (by linarith [show 2*log x ≤ a from le_max_right _ _])
  rw [div_le_iff₀ h] at hb
  linarith

end SIFS

end SimilarityDimension

import SimilarityDimension.CommonGate
import SimilarityDimension.Typical

/-! The positive excess in the projected small-ball exponent pays for a detectable moving component. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real Filter
variable {δ ρ c h p q M R : ℝ}

lemma late_decay (hp : c < p) (R : ℝ) :
    ∀ᶠ h : ℝ in atTop, R*exp (-(p*h)) ≤ exp (-(c*h)) := by
  simpa only [neg_mul] using late_charge (neg_lt_neg hp) R

lemma late_small (hp : 0 < p) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in atTop, exp (-(p*h)) ≤ δ := by
  filter_upwards [late_exp hp δ⁻¹] with h hh
  rw [exp_neg,inv_le_comm₀ (exp_pos _) hd]
  exact hh.le

lemma fine_factor (hm : 0 ≤ M) {n : ℕ} (hn : exp ((1-2*δ)*h) ≤ n) :
    M*(exp ((2*p+2*δ)*h) *
      (exp (-((p-1+ρ)*h))*(n:ℝ)⁻¹*(2*exp (-((p-δ)*h))))) ≤
      2*M*exp (-((ρ-5*δ)*h)) := by
  have hh : (n:ℝ)⁻¹ ≤ exp (-((1-2*δ)*h)) := by rw [exp_neg];simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) hn
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
      (by positivity)) (exp_pos _).le) hm) ?_
  rw [mul_left_comm _ (2:ℝ) (exp _),←exp_add,←exp_add,mul_left_comm _ (2:ℝ),←exp_add]
  rw [show (2*p+2*δ)*h + (-((p-1+ρ)*h) + -((1-2*δ)*h) + -((p-δ)*h)) =
    -((ρ-5*δ)*h) by ring]
  exact le_of_eq (by ring)

lemma arc_price (hp : c < p) (hρ : c < ρ-5*δ) (hm : 0 ≤ M) (D : ℝ) :
    ∀ᶠ h : ℝ in atTop, ∀ n : ℕ, exp ((1-2*δ)*h) ≤ n →
      2*(exp (-(p*h))+M*(exp ((2*D+2*δ)*h)*
        (exp (-((D-1+ρ)*h))*(n:ℝ)⁻¹*(2*exp (-((D-δ)*h))))) ) ≤
      exp (-(c*h)) := by
  filter_upwards [late_decay hp 4,late_decay hρ (8*M)] with h h1 h2
  intro n hn
  linarith only [h1,h2,fine_factor (p:=D) (ρ:=ρ) hm hn]

end SimilarityDimension

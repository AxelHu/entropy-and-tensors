import SimilarityDimension.Reach
import DiagonalDimension.Kraft
import DiagonalDimension.PairLaw

/-! A variational test of the mutual information between a fair bit and an observation. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ X Y : Type*} [Fintype Ω] [Fintype Γ]

def fair : Law Bool where
  p _ := 1/2
  nn _ := by norm_num
  total := by norm_num

lemma mean_fair (f : Bool → ℝ) : mean fair f = (f false + f true) / 2 := by
  simp [mean,fair]
  ring

lemma fair_H : fair.H id = log 2 := by
  rw [DiagonalDimension.H_id]
  simp [fair]

def wager (r : ℝ) (b : Bool) := (1 + if b then r else -r) / 2

lemma wager_pos {r : ℝ} (hr : |r| ≤ 1/2) (b : Bool) : 0 < wager r b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hr
  cases b <;> simp [wager] <;> linarith

lemma wager_KL (μ : Law Ω) (bit : Ω → Bool) {r : ℝ} (hr : |r| ≤ 1/2) :
    μ.H bit ≤ mean μ (fun x => -log (wager r (bit x))) := by
  apply kraft μ bit (wager r) (fun z => (wager_pos hr z).le) (fun x _ => wager_pos hr _)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun z _ _ => (wager_pos hr z).le)) ?_
  simp [wager]
  linarith

lemma bit_KL (μ : Law Ω) (bit : Ω → Bool) (f : Ω → X)
    (r : X → ℝ) (hr : ∀ x, |r x| ≤ 1/2) :
    CE μ f bit ≤ mean μ (fun x => -log (wager (r (f x)) (bit x))) := by
  rw [CE_eq,←disintegrate μ f (fun x => -log (wager (r (f x)) (bit x)))]
  refine mean_le μ fun x hx => (wager_KL _ bit (hr (f x))).trans ?_
  refine mean_le _ fun y hy => ?_
  rw [(post_pos μ f hx).mp hy |>.2]

lemma log_linear {x : ℝ} (hx : |x| ≤ 1/2) : x - 2*x^2 ≤ log (1+x) := by
  have hp : 0 < 1+x := by linarith [(abs_le.mp hx).1]
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have ha : (1+x)⁻¹ ≤ 1-x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x+1/2 by linarith [(abs_le.mp hx).1])]
  linarith

end SimilarityDimension

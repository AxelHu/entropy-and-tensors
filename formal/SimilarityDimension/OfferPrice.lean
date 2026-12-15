import SimilarityDimension.Reach

/-! Charging distinct displacements to lists and recovering a full logarithm. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω K F : Type*} [Fintype Ω] (μ : Law Ω) (k : Ω → K) (f : Ω → F)
  (R : ℕ → Ω → Ω → Prop)

variable {M : ℕ} {B C : ℝ}

lemma clipped_sum (x : Ω) (hC : 0 ≤ C)
    (b : Finset K) (hB : (b.card:ℝ) ≤ B)
    (hb : ∀ j ∈ range M, ∀ y, R j x y → k y ∈ b)
    (hc : ∀ y, (((range M).filter (fun j => R j x y)).card:ℝ) ≤ C) :
    ∑ j ∈ range M, clipped μ k R j x ≤ C*B := by
  refine le_trans (sum_le_sum (fun j _ => min_le_left _ _)) ?_
  unfold charge
  rw [←mean_sum]
  have he := mul_le_mul_of_nonneg_left ((info_budget μ k b).trans hB) hC
  rw [←mean_left] at he
  refine le_trans (mean_le _ fun y hy => ?_) he
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  by_cases h : k y ∈ b
  · rw [if_pos h,info,exp_neg,exp_log (prob_pos μ k hy)]
    exact mul_le_mul_of_nonneg_right (hc y) (inv_nonneg.mpr (prob_ge _ _ _))
  · have hz : (range M).filter (fun j => R j x y) = ∅ := by
      ext j
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun e => h (hb j e.1 y e.2)
    rw [hz,card_empty,Nat.cast_zero,zero_mul,if_neg h,mul_zero]

lemma charge_sum (hC : 0 ≤ C)
    (hb : ∀ x, ∃ b : Finset K, (b.card:ℝ) ≤ B ∧ ∀ j ∈ range M, ∀ y, R j x y → k y ∈ b)
    (hc : ∀ x y, (((range M).filter (fun j => R j x y)).card:ℝ) ≤ C) :
    ∑ j ∈ range M, mean μ (clipped μ k R j) ≤ C*B := by
  have hh x : ∑ j ∈ range M, clipped μ k R j x ≤ C*B := by
    obtain ⟨b,hb,he⟩ := hb x
    exact clipped_sum μ k R x hC b hb he (hc x)
  have h := mean_mono μ hh
  rwa [mean_const,mean_sum] at h

theorem offer_entropy (hM : 0 < M) (hC : 0 ≤ C)
    (hr : ∀ x y, R 0 x y ↔ k y = k x ∧ f y = f x)
    (hb : ∀ x, ∃ b : Finset K, (b.card:ℝ) ≤ B ∧ ∀ j ∈ range M, ∀ y, R j x y → k y ∈ b)
    (hc : ∀ x y, (((range M).filter (fun j => R j x y)).card:ℝ) ≤ C)
    {P : Ω → Ω → Prop} (hp : Offer μ P ((M:ℝ)^2)⁻¹)
    (he : ∀ j x y z, P x y → R j y z → R (j+1) x z) :
    log (M:ℝ) - C*B ≤ CE μ k f := by
  have hs := charge_start μ k f R hr (log (M:ℝ))
  rw [exp_log (by positivity)] at hs
  have hu := charge_sum μ k R hC hb hc
  have hv (j : ℕ) (hj : j ∈ range M) :
      mean μ (clipped μ k R 0) ≤ mean μ (clipped μ k R j) + M*((M:ℝ)^2)⁻¹ :=
    (offer_chain μ k R hp he j).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity)))
  have hh := sum_le_sum hv
  rw [sum_add_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    ← mul_assoc,← pow_two,mul_inv_cancel₀ (by positivity)] at hh
  linarith

end SimilarityDimension

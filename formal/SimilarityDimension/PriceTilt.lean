import SimilarityDimension.Prices
import DiagonalDimension.Surprise

/-! An exponential tilt from strictly positive conditional information surplus. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {Ω K X : Type*} [Fintype Ω]

lemma small_tilt (B : ℝ) : ∃ θ : ℝ, 0 < θ ∧ ∀ t : ℝ, |t| ≤ B →
    Real.exp (-θ*t) ≤ 1 + θ - θ*t := by
  let c := 1 + |B| + B^2
  have hc : 0 < c := by unfold c; positivity
  let θ := c⁻¹
  have hp : 0 < θ := inv_pos.mpr hc
  refine ⟨θ,hp,fun t ht => ?_⟩
  have he : θ * c = 1 := inv_mul_cancel₀ hc.ne'
  have hh : |-θ*t| ≤ 1 := by
    rw [abs_mul,abs_neg,abs_of_pos hp,←he]
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold c
    linarith [sq_nonneg B,le_abs_self B]
  have hs : (-θ*t)^2 ≤ θ := by
    rw [neg_mul,neg_sq,mul_pow,pow_two θ,mul_assoc]
    apply mul_le_of_le_one_right hp.le
    rw [←he]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at ht'
    unfold c
    linarith [abs_nonneg B]
  linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hh)).2]

theorem surplus_tilt (μ : Law Ω) (k : Ω → K) (r : Ω → ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ f : Ω → X, mean μ r + 1 ≤ CE μ k f →
    mean μ (fun x => Real.exp (-θ*(surprise μ k f x - r x))) ≤ 1 := by
  obtain ⟨B,hB⟩ := (Set.finite_range fun s : Finset Ω => |Real.log (μ.mass s)|).bddAbove
  obtain ⟨C,hC⟩ := (Set.finite_range fun x => |r x|).bddAbove
  obtain ⟨θ,hp,hθ⟩ := small_tilt (B+B+C)
  refine ⟨θ,hp,fun f hf => ?_⟩
  have hm := mean_mono μ fun x => hθ (surprise μ k f x - r x) (by
    refine (abs_sub _ _).trans (add_le_add ?_ (hC (Set.mem_range_self x)))
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [info,abs_neg]
    · exact hB (Set.mem_range_self (cell (finer k f) x))
    · exact hB (Set.mem_range_self (cell k x)))
  rw [mean_sub,mean_const,mean_left,mean_sub,surprise_mean] at hm
  linarith [mul_le_mul_of_nonneg_left hf hp.le]

end SimilarityDimension

import SimilarityDimension.Escape
import SimilarityDimension.ActiveArc

/-! An exponential uniform anti-concentration bound at all affine probes of a finite coding. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real Metric Topology Filter
variable {b k : ℕ} {δ B τ : ℝ}


variable [Module.Finite ℝ E]

theorem avoids (hf : D.Full) (hτ : 0 < τ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ t : ℝ in atTop, ∀ m : ℕ, K*t ≤ m →
      ∀ p : Param E, mean (D.law m) (D.misses p (exp (-(τ*t)))) ≤ exp (-(c*t)) := by
  obtain ⟨b,δ,hb,hδ,h⟩ := D.full_frame hf
  have hp := D.strain_pos b
  let a := τ/(2*D.strain b)
  have ha : 0 < a := by unfold a; positivity
  let K := (a+1)*b
  have hd := D.floor_pos b
  refine ⟨D.floorMass b*a,K,mul_pos hd ha,by unfold K;positivity,?_⟩
  filter_upwards [late_charge (show -τ < -(τ/2) by linarith) (δ*exp (-D.strain b))⁻¹,
    eventually_ge_atTop (1:ℝ)] with t ht hh
  intro m hm p
  let k := ⌈a*t⌉₊
  have hl : a*t ≤ k := Nat.le_ceil _
  have hu : (k:ℝ) < a*t+1 := Nat.ceil_lt_add_one (mul_nonneg ha.le (by linarith))
  have hk : k*b ≤ m := by
    have hh' : (k:ℝ)*b ≤ m := by
      refine le_trans ?_ hm
      unfold K; rw [mul_right_comm (a+1)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact_mod_cast hh'
  have hi : exp (-(τ*t)) ≤ δ*exp (-(D.strain b*k)) := by
    rw [inv_mul_le_iff₀ (by positivity),neg_mul,neg_mul, mul_assoc,←exp_add] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hδ.le)
    have hs : D.strain b*a=τ/2 := by unfold a;field_simp
    linarith only [mul_lt_mul_of_pos_left hu hp,congrArg (·*t) hs]
  refine le_trans (mean_mono _ fun x => ?_) ((D.dodge hδ h k hk p).trans ?_)
  · exact mark_mono fun hx => hx.trans_le (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rw [exp_le_exp,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl hd.le

end SIFS

end SimilarityDimension

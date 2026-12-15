import SimilarityDimension.Light

/-! Entropy from a large piece with small balls, without a partition-boundary assumption. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {Ω Γ K X E : Type*} [Fintype Ω] [Fintype Γ] [NormedAddCommGroup E]

variable {μ : Law Ω} {f : Ω → E} {a r e : ℝ}
open Real

lemma Piece.restrict (h : Piece μ f r (exp (-a)) e) (k : Ω → K)
    (hk : ∀ x y, k x = k y → ‖f x - f y‖ ≤ r)
    (ha : 0 ≤ a) :
    a * (1-e) - 1 ≤ μ.H k := by
  obtain ⟨g,hg,hz⟩ := h
  let u (x : Ω) := if g x then (1:ℝ) else 0
  let q (x : Ω) := prob μ k (k x)
  have hu : 1-e ≤ mean μ u := by
    have hw (x) : (if g x then (0:ℝ) else 1) = 1 - u x := by
      unfold u; split <;> simp
    simp_rw [hw,mean_sub,mean_const] at hg
    linarith
  have hw : mean μ (fun x => u x * q x) ≤ exp (-a) := by
    let j (x y : Ω) := if g x ∧ k x = k y then (1:ℝ) else 0
    have hj (x : Ω) : u x * q x = mean μ (j x) := by
      unfold u q j
      by_cases hx : g x
      · rw [if_pos hx,one_mul,←indicator]
        exact mean_eq _ fun y _ => by simp only [hx,true_and,show k x=k y ↔ k y=k x from eq_comm]
      simp [hx]
    simp_rw [hj]
    rw [mean_mul]
    refine le_trans (mean_mono _ fun y => ?_) (mean_const μ (exp (-a))).le
    refine le_trans (mean_mono _ fun x => ?_) (hz (f y))
    by_cases he : g x ∧ k x = k y
    · simp [j,he.1,he.2,hk x y he.2]
    unfold j
    rw [if_neg he]
    split <;> simp
  have hb : mean μ (fun x => a*u x - exp a*(u x * q x)) ≤ μ.H k := by
    rw [H_mean]
    refine mean_le _ fun x hx => ?_
    have hq : 0 < q x := prob_pos _ _ hx
    by_cases he : g x
    · have ht := log_le_sub_one_of_pos (mul_pos (exp_pos a) hq)
      rw [log_mul (exp_pos _).ne' hq.ne',log_exp] at ht
      rw [show u x = 1 by simp [u,he],mul_one,one_mul]
      change a - exp a * q x ≤ -log (q x)
      linarith
    rw [show u x = 0 by simp [u,he],mul_zero,zero_mul,mul_zero,sub_zero]
    exact neg_nonneg.mpr (log_nonpos hq.le (μ.mass_le_one _))
  rw [mean_sub,mean_left,mean_left] at hb
  have hh := mul_le_mul_of_nonneg_left hw (exp_pos a).le
  rw [←exp_add,add_neg_cancel,exp_zero] at hh
  linarith [mul_le_mul_of_nonneg_left hu ha]

end SimilarityDimension

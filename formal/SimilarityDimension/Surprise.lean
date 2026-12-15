import SimilarityDimension.Popular

/-! A lower-tail estimate and an entropy upper bound control the upper tail of conditional surprise. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ K I J : Type*} [Fintype Ω] [Fintype Γ]
    {P Q : Ω → Prop} {μ : Law Ω} {ν : Law Γ} {B R s : ℝ}

lemma ce_surprise (μ : Law Ω) (k : Ω → K) (f : Ω → I) :
    CE μ k f = mean μ (fun x => -log (cellCredit μ k f x)) := by
  rw [CE_eq]
  simp_rw [H_mean]
  exact disintegrate_on μ k (fun x y => -log (prob (post μ k x) f (f y)))
    (fun x y he => by simp only [post_eq μ k he])

lemma surprise_floor (μ : Law Ω) (k : Ω → K) (f : Ω → I)
    {L U : ℝ} :
    L+(U-L)*pct μ (fun x => ¬Popular μ k f U x) - |L| *pct μ (Popular μ k f L)
      ≤ CE μ k f := by
  rw [ce_surprise]
  unfold pct
  rw [←mean_left,←mean_left,←mean_const μ L,←mean_add,←mean_sub,mean_const]
  refine mean_le μ fun x hx => ?_
  have hp : 0 < cellCredit μ k f x := prob_pos _ _ ((post_pos μ k hx).mpr ⟨hx,rfl⟩)
  have hh (t : ℝ) (h : ¬Popular μ k f t x) : t ≤ -log (cellCredit μ k f x) := by
    have := log_le_log hp (lt_of_not_ge h).le
    rw [log_exp] at this
    linarith
  by_cases hu : Popular μ k f U x
  · rw [mark_false (not_not.mpr hu)]
    by_cases he : Popular μ k f L x
    · rw [mark_true he]
      have he' : log (cellCredit μ k f x) ≤ 0 := log_nonpos hp.le (m_cap _ _)
      linarith [le_abs_self L]
    rw [mark_false he];linarith [hh L he]
  rw [mark_true hu]
  linarith [hh U hu,mul_nonneg (abs_nonneg L) (mark_nn (Popular μ k f L x))]

end SimilarityDimension

import DiagonalDimension.Posterior

/-! Inverse-probability weights remove the information cost of any box of admissible outcomes. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω K X : Type*} [Fintype Ω] (μ : Law Ω)

def info (f : Ω → X) (x : Ω) := -Real.log (prob μ f (f x))

def surprise (k : Ω → K) (f : Ω → X) (x : Ω) :=
    info μ (finer k f) x - info μ k x

lemma info_mean (f : Ω → X) : mean μ (info μ f) = μ.H f := (H_mean μ f).symm

lemma surprise_mean (k : Ω → K) (f : Ω → X) :
    mean μ (surprise μ k f) = CE μ k f := by
  unfold surprise CE
  rw [mean_sub,info_mean,info_mean]

lemma surprise_post (k : Ω → K) (f : Ω → X) {x y : Ω}
    (hx : 0 < μ.p x) (hy : 0 < (post μ k x).p y) :
    surprise μ k f y = info (post μ k x) f y := by
  obtain ⟨hp,he⟩ := (post_pos μ k hx).mp hy
  rw [←post_eq _ _ he,surprise,info,info,info,post_prob _ _ _ hp,
    Real.log_div (prob_pos _ _ hp).ne' (prob_pos _ _ hp).ne']
  ring

lemma info_budget (f : Ω → X) (U : Finset X) :
    mean μ (fun x => if f x ∈ U then Real.exp (info μ f x) else 0) ≤ U.card := by
  let g (z : X) := if z ∈ U then Real.exp (-Real.log (prob μ f z)) else 0
  refine (source_sum μ f g).trans_le ?_
  refine le_trans (sum_le_sum (g:=fun z => if z ∈ U then (1:ℝ) else 0) ?_) ?_
  · intro z _
    by_cases h : z ∈ U
    · unfold g
      simp only [if_pos h,Real.exp_neg]
      rcases (prob_ge μ f z).eq_or_lt with he|hp
      · simp [←he]
      rw [Real.exp_log hp,mul_inv_cancel₀ hp.ne']
    simp [g,h]
  · rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card fun z hz => (mem_filter.mp hz).2)

lemma surprise_budget (k : Ω → K) (f : Ω → X) (U : K → Finset X)
    {C : ℝ} (hc : ∀ i, ((U i).card:ℝ) ≤ C) :
    mean μ (fun x => if f x ∈ U (k x) then Real.exp (surprise μ k f x) else 0) ≤ C := by
  rw [←disintegrate μ k,←mean_const μ C]
  refine mean_le _ fun x hx => le_trans ?_ ((info_budget (post μ k x) f (U (k x))).trans (hc _))
  refine mean_le _ fun y hy => ?_
  rw [surprise_post _ _ _ hx hy, ((post_pos μ k hx).mp hy).2]

end DiagonalDimension

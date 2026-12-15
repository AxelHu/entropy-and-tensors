import SimilarityDimension.Acceptance
import SimilarityDimension.Rejection

/-! Paying once for absence of a visible shift and once for rotated confusion. -/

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
variable {a b s t h R C α β : ℝ} {X Y : W A m → E}

open Module
variable [FiniteDimensional ℝ E]

variable {H : Subgroup (Spin E)} {δ c L : ℝ} {k : ℕ}

variable {D} {z : E} {η M : ℝ}

variable {g j l f : ℕ} {τ : ℝ} {x y u v : W A n} {V : Submodule ℝ E}

variable {d K : ℝ}

omit [FiniteDimensional ℝ E] in
lemma conditional_pct {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {μ : Law Ω} {ν : Law Γ}
    {P : Ω → Prop} {Q : Ω × Γ → Prop} {p q : ℝ} (hq : 0 ≤ q)
    (hP : pct μ (fun x => ¬P x) ≤ p) (hQ : ∀ x, P x → pct ν (fun y => Q (x,y)) ≤ q) :
    pct (indep μ ν) Q ≤ p+q := by
  rw [pct_prod]
  refine le_trans ?_ (add_le_add hP (mean_const μ q).le)
  rw [pct,←mean_add]
  refine mean_mono μ fun w => ?_
  by_cases hh : P w
  · exact (hQ w hh).trans (le_add_of_nonneg_left (mark_nn _))
  rw [mark_true hh]
  exact (pct_le _ _).trans (le_add_of_nonneg_right hq)

lemma joint_risk (hv : D.Stable (active H)) (he : Even l)
    (hr : Resolves E δ (grain l)) (hu : 128*τ ≤ δ/4*(log 4/4))
    (h₁ : ∀ p : Param E, mean (D.law f) (D.misses p (exp (-(δ/2*grain l)))) ≤ exp (-(d*grain l)))
    (h₂ : D.Compares H k (exp (3*grain l)) (exp (-grain l)))
    (h₃ : ∀ G : W A (f+k), D.Ready m (offset j (D.L G)) (grain l))
    (h₄ : D.Resists H δ c D.halo D.blur (grain l))
    (hn : D.NextTo j x y) (ha : D.Apart (active H) j l τ x y) :
    pct (indep (D.law f) (D.source k m)) (fun w =>
      D.confusion δ D.blur (grain l) (D.distanceLabel j w.1) (D.impulse j x y w.1) w.2)
      ≤ exp (-(d*grain l))+exp (-(c*grain l)) := by
  refine conditional_pct (μ:=D.law f) (ν:=D.source k m)
    (Q:=fun w => D.confusion δ D.blur (grain l) (D.distanceLabel j w.1) (D.impulse j x y w.1) w.2)
    (P:=fun w => exp (-(δ*grain l)) ≤
    ‖(active H).starProjection (D.impulse j x y w)‖) (exp_pos _).le ?_ (fun w hw => ?_)
  · refine le_trans ?_ (h₁ (selectRows (active H) (D.par x-D.par y)))
    exact pct_mono (D.law f) (Q:=fun w =>
      ‖evalAt (D.B w) (selectRows (active H) (D.par x-D.par y))‖ <
      exp (-(δ/2*grain l))*‖selectRows (active H) (D.par x-D.par y)‖)
      (fun w hh => ha.detectable he hu hr hv w (lt_of_not_ge hh))
  exact h₄ k m (D.distanceLabel j w) h₂ (fun r => by rw [distance_cat];exact h₃ _)
    (D.impulse j x y w) (hn.impulse_bound w) hw

end SIFS

end SimilarityDimension

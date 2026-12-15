import SimilarityDimension.Decision

/-! A union bound against the entire small list of rival representatives; no choice of an unknown word is needed. -/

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

lemma positive_test {S : Finset (W A n)} (hn : ∀ y ∈ S, D.NextTo j x y)
    (ht : n*D.high+octave j+2*grain l ≤ t) (hw : 2*grain l ≤ f*D.low) (he : Even l)
    (hu : D.NextTo (j+l/2) x u)
    (hc : ∀ G : W A (f+k), pct (D.law m) (fun p =>
      ¬ D.usual δ (grain l) (offset j (D.L G)) p) ≤ 1/8)
    (hM : 0 ≤ M) (hs : (S.card:ℝ)*M ≤ 1/4)
    (hb : ∀ y ∈ S, D.Apart V j l τ x y →
      pct (indep (D.law f) (D.source k m)) (fun w =>
        D.confusion δ D.blur (grain l) (D.distanceLabel j w.1)
          (D.impulse j x y w.1) w.2) ≤ M) :
    1/2 ≤ D.response (g:=f+k) m t (D.decision V δ t τ j l m x S) u := by
  let μ := indep (D.law f) (D.source k m)
  let P (w : W A f × W A k × W A m) :=
    D.usual δ (grain l) (D.distanceLabel j w.1 (D.L w.2.1)) w.2.2
  let Q (y : W A n) (w : W A f × W A k × W A m) :=
    D.Apart V j l τ x y ∧ D.confusion δ D.blur (grain l)
      (D.distanceLabel j w.1) (D.impulse j x y w.1) w.2
  let T (w : W A f × W A k × W A m) :=
    D.decision V δ t τ j l m x S (D.lens t (u,cat (w.1,w.2.1),w.2.2))
  have hP : pct μ (fun w => ¬P w) ≤ 1/8 := by
    unfold μ
    rw [pct_prod]
    refine le_trans (mean_mono _ fun i => ?_) (mean_const _ _).le
    rw [source,pct_prod]
    refine le_trans (mean_mono _ fun r => ?_) (mean_const _ _).le
    simpa only [P,distance_cat] using hc (cat (i,r))
  have hQ : pct μ (fun w => ∃ y ∈ S, Q y w) ≤ 1/4 := by
    refine (pct_union S Q (fun _ h => h) ?_).trans hs
    intro y hy
    by_cases ha : D.Apart V j l τ x y
    · exact (pct_mono _ fun _ h => h.2).trans (hb y hy ha)
    rw [pct_none _ fun _ h => ha h.1]
    exact hM
  have he' : pct μ (fun w => ¬T w) ≤ 1/8+1/4 := by
    refine (pct_two _ _ _ _ (fun w h => ?_)).trans (add_le_add hP hQ)
    by_cases hp : P w
    · refine Or.inr ?_
      by_contra hh
      exact h (accept_good hn ht hw he hu hp (fun y hy ha hb' => hh ⟨y,hy,ha,hb'⟩))
    exact Or.inl hp
  rw [pct_sub] at he'
  rw [response_word]
  have hi : 1/2 ≤ pct μ T := by linarith only [he']
  rw [show μ = indep (D.law f) (D.source k m) from rfl,pct_prod] at hi
  exact hi

end SIFS

end SimilarityDimension

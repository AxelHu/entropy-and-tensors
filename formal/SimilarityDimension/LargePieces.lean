import SimilarityDimension.Pieces
import SimilarityDimension.HeavyCells
import SimilarityDimension.Clip
import SimilarityDimension.ActiveArc

/-! Small-ball bounds at an arbitrary fixed multiple of the resolution, simultaneously in all directions. -/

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


variable {D} {Γ : Set (Submodule ℝ E)} {k p : ℝ}

lemma Good.enlarge (hg : D.Good Γ k) (hp : p < k) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ m : ℕ, t ≤ m*D.low → ∀ V ∈ Γ,
      ∃ G : W A m → Prop,
        pct (D.law m) (fun y => ¬G y) ≤ exp (-(c*t)) ∧
        Narrow (D.law m) (D.shadowB V) G (R*exp (-t)) (exp (-(p*t))) := by
  obtain ⟨c,C,hc,_,hh⟩ := hg
  let d := |R|+1
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*d),eventually_ge_atTop ((C+k*d)/(k-p))] with t ht ht'
  intro m hm V hv
  obtain ⟨G,h1,h2⟩ := hh V hv m (t-d) (by linarith) (by linarith)
  refine ⟨G,?_,fun z => ?_⟩
  · refine le_trans ?_ (h1.trans (exp_le_exp.mpr ?_))
    · exact mean_mono _ fun y => by by_cases h : G y <;> simp [mark,h]
    linarith [mul_le_mul_of_nonneg_left ht hc.le]
  have hl : R*exp (-t) ≤ exp (-(t-d)) := by
    rw [show -(t-d)=d+ -t by ring,exp_add]
    exact mul_le_mul_of_nonneg_right
      (by unfold d; linarith [le_abs_self R,add_one_le_exp (|R|+1)]) (exp_pos _).le
  refine le_trans (pct_mono _ fun y hy => ?_)
    ((show pct (D.law m) (fun y => G y ∧ ‖D.shadowB V y-z‖ ≤ exp (-(t-d))) ≤
      exp (C-k*(t-d)) from by simpa [pct,mark] using h2 z).trans
      (exp_le_exp.mpr (by linarith [(div_le_iff₀ (sub_pos.mpr hp)).mp ht'])))
  exact ⟨hy.1,hy.2.trans hl⟩

lemma large_ambient (D : SIFS A E) (hp : p < D.dim) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ m : ℕ, t ≤ m*D.low →
      ∃ G : W A m → Prop, pct (D.law m) (fun y => ¬G y) ≤ exp (-(c*t)) ∧
        Narrow (D.law m) D.B G (R*exp (-t)) (exp (-(p*t))) := by
  obtain ⟨k,hk,hl⟩ := exists_between hp
  obtain ⟨c,hc,he⟩ := (D.ambient_good hl).enlarge hk R
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with t ht
  intro m hm
  have hh : (D.shadowB ⊥ : W A m → E) = D.B := by funext; simp [shadowB]
  simpa only [hh] using ht m hm ⊥ rfl

end SIFS

end SimilarityDimension

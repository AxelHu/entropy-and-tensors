import SimilarityDimension.MarchList
import SimilarityDimension.MarchCount

/-! Uniform separation from a small translate on all sufficiently long finite codings. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module Real
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (X : Ω → E) (z : E) (M : ℕ)

lemma offer_count [Fintype Ω] (μ : Law Ω) (hM : 0 < M)
    {c C : ℝ} (hc : 0 < c) (hl : c ≤ ‖z‖) (hu : ‖z‖ ≤ C)
    (h : Offer μ (move X z M) (error M)) :
    log (M:ℝ) - timesCap E c * crossCap E C ≤
      CE μ (fun x => view z M (X x)) (fun x => bucket (X x)) := by
  refine offer_entropy _ _ _ (tower X z M) hM ?_ (tower_start X z M)
    (tower_box X z M hu) (tower_times X z M hc hl) h (tower_step X z M)
  unfold timesCap
  positivity

omit [FiniteDimensional ℝ E] in
lemma unit_line {z : E} (hz : 0 < ‖z‖) :
    ∃ v : E, ‖v‖ = 1 ∧ line v = line z := by
  refine ⟨‖z‖⁻¹ • z,?_,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
    (inv_ne_zero hz.ne')) _⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_cancel₀ hz.ne']

namespace SIFS
variable {A : Type*} [Fintype A] (D : SIFS A E) {n : ℕ}

def zoom (t : ℝ) (x : W A n) := exp t • D.B x

lemma view_eq {v : E} (ht : 0 < M) (t : ℝ) (hv : line v = line z) (x : W A n) :
    view z M (D.zoom t x) = D.cross v (log M) t x := by
  simp only [view,zoom,cross,observe,side,snap,shadowB,hv,map_smul,
    exp_sub,exp_log (Nat.cast_pos.mpr ht),div_eq_inv_mul,mul_smul]

open Filter

theorem no_shift (hs : D.Strict) (c C : ℝ) (hc : 0 < c) :
    ∃ δ T : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ t : ℝ, T ≤ t → t ≤ n * D.low →
    ∀ z : E, c ≤ ‖z‖ → ‖z‖ ≤ C →
    ¬ Offer (D.law n) (fun x y => ‖D.zoom t y - D.zoom t x - z‖ ≤ δ) δ := by
  obtain ⟨ρ,R,hρ,hv⟩ := D.vertical hs
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨m,hm,hh,he⟩ := ((eventually_gt_atTop (0:ℕ)).and ((ht.eventually
    (eventually_ge_atTop D.high)).and (ht.eventually
      (eventually_gt_atTop ((R + timesCap E c * crossCap E C)/ρ))))).exists
  refine ⟨error m,log m,by unfold error; positivity,fun n t hm' ht' z hl hu h => ?_⟩
  obtain ⟨v,h₁,h₂⟩ := unit_line (hc.trans_le hl)
  have h₃ := offer_count (D.zoom t) z m (D.law n) hm hc hl hu h
  have h₄ := hv n (log m) t hh hm' ht' v h₁
  simp_rw [D.view_eq z m hm t h₂] at h₃
  change _ ≤ CE _ _ (D.observe t) at h₃
  have h₅ : (R + timesCap E c * crossCap E C)/ρ < log m := he
  rw [div_lt_iff₀ hρ] at h₅
  linarith

end SIFS

end SimilarityDimension

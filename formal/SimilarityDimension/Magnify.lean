import SimilarityDimension.LargePieces

/-! Transferring ambient small-ball bounds to a scene with truncation error. -/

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

variable {D} {G : W A m → Prop}

lemma Scene.narrow (hc : D.Scene X α β R) (ha : 0 < α) {p r : ℝ}
    (hr : 2*C+R ≤ α*r) (hn : Narrow (D.law m) D.B G r p) :
    Narrow (D.law m) X G C p := by
  intro z
  by_cases hx : ∃ x, ‖X x-z‖ ≤ C
  · obtain ⟨x,hx⟩ := hx
    refine le_trans (pct_mono _ fun y hy => ?_) (hn (D.B x))
    have he := (norm_sub_le_norm_sub_add_norm_sub (X y) z (X x)).trans
      (add_le_add hy.2 ((norm_sub_rev _ _).le.trans hx))
    exact ⟨hy.1,(mul_le_mul_iff_right₀ ha).mp ((hc.pull ha he).trans (by linarith))⟩
  rw [pct_none _ (fun x h => hx ⟨x,h.2⟩)]
  exact (pct_nn _ _).trans (hn 0)

lemma Scene.bound (hc : D.Scene X D.alpha 1 (2*D.radius*s^2)) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (x y : W A m) : ‖X x-X y‖ ≤ 4*D.radius := by
  refine (hc.upper D.alpha_pos.le x y).trans ?_
  linarith only [mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2*D.radius)
    (pow_le_one₀ hs hs' (n:=2))]

lemma Ready.room (hr : D.Ready m a h) : 2*h ≤ m*D.low := by
  linarith [hr.1,hr.2.2,D.high_pos]

lemma Ready.half (hr : D.Ready m a h) : h ≤ m*D.low := by
  linarith [hr.2.1,hr.room]

lemma Ready.unit (hr : D.Ready m a h) : exp (-h) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr hr.2.1)

end SIFS

end SimilarityDimension

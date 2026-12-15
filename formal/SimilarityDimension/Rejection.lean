import SimilarityDimension.Decision

/-! The test admits a false candidate only on a rare cell translated beside a short list. -/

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

def falseCost (D : SIFS A E) (δ h : ℝ) :=
  (crowd E (D.blur+finrank ℝ E))^2 * exp (-(δ*h))

lemma accept_bad {S : Finset (W A n)} (hn : D.NextTo j x y)
    (ht : n*D.high+octave j+2*grain l ≤ t) (hw : 2*grain l ≤ f*D.low) (he : Even l)
    (hy : y ∈ S) (ha : D.Apart V j l τ x y) (hv : D.NextTo (j+l/2) y v)
    (w : W A f) (r : W A k) :
    pct (D.law m) (fun q =>
      D.decision V δ t τ j l m x S (D.lens t (v,cat (w,r),q))) ≤
      D.falseCost δ (grain l) := by
  let a := offset j (D.L (cat (w,r)))
  let Z := (D.O r)⁻¹ (D.impulse j x y w)
  have h := rare_reaches (D.law m) (D.closeUp a) (D.ordinary δ (grain l))
    (D.extended δ (grain l)) D.blur_nn (exp_pos (-grain l))
    (exp_le_one_iff.mpr (neg_nonpos.mpr (grain_nn _))) (-Z)
  refine (pct_mono _ fun q hq => ?_).trans (h.trans_eq ?_)
  · obtain ⟨⟨u,hu,p,hp,hp'⟩,hh⟩ := hq
    refine ⟨hh y hy ha v hv q rfl,p,hp,?_⟩
    have he' := report_clash (w:=w) (r:=r) (p:=p) (q:=q) ht hw he hn hu hv hp'
    rw [norm_sub_rev]
    change ‖D.closeUp a q + -Z - D.closeUp a p‖ ≤ _
    rw [show D.closeUp a q + -Z - D.closeUp a p = D.closeUp a q - (D.closeUp a p + Z) by abel]
    exact he'
  rw [falseCost,ordinary,extended,show (2*D.dim+δ)*grain l-(2*D.dim+2*δ)*grain l =
    -(δ*grain l) by ring]

lemma negative_test {S : Finset (W A n)} (hn : D.NextTo j x y)
    (ht : n*D.high+octave j+2*grain l ≤ t) (hw : 2*grain l ≤ f*D.low) (he : Even l)
    (hy : y ∈ S) (ha : D.Apart V j l τ x y) (hv : D.NextTo (j+l/2) y v) (k m : ℕ) :
    D.response (g:=f+k) m t (D.decision V δ t τ j l m x S) v ≤ D.falseCost δ (grain l) := by
  rw [response_word]
  refine le_trans (mean_mono _ fun w => ?_) (mean_const _ _).le
  rw [source,pct_prod]
  exact (mean_mono _ fun r => accept_bad hn ht hw he hy ha hv w r).trans (mean_const _ _).le

end SIFS

end SimilarityDimension

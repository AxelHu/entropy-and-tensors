import SimilarityDimension.Lens

/-! The initial report already predicts the natural reading. Only a sublinear camera budget remains. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

def viewFee := cellFee E (finrank ℝ E + 2*D.radius)

lemma portrait_floor (g m : ℕ) {t : ℝ} (ht : n*D.high ≤ t) :
    D.reading n-D.viewFee ≤ mi (indep (D.law n) (D.source g m)) (D.lens t)
      (fun x => D.report x.1) := by
  let μ := indep (D.law n) (D.source g m)
  let l (x : W A n × W A g × W A m) := D.L x.1
  let q (x : W A n × W A g × W A m) := D.Q x.1
  have hh : CE μ (finer (D.lens t) l) q ≤ D.viewFee := by
    refine reading_fee μ (finer (D.lens t) l) (fun x => D.P x.1) (R:=finrank ℝ E + 2*D.radius) fun x y e =>
      D.distant ht _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have he := maps_fst (D.law n) (D.source g m)
  rw [mi_swap,mi,he.entropy D.report]
  change _ ≤ D.bill n - CE μ (D.lens t) (finer l q)
  rw [D.bill_eq,CE_chain]
  have hi : CE μ (D.lens t) l ≤ (D.law n).H D.L := (CE_le μ _ _).trans_eq (he.entropy D.L)
  linarith

def budget (n g : ℕ) := n*D.s + D.toll + g*D.h - D.reading n + D.viewFee +
  cellFee E ((finrank ℝ E + 1)^2)

variable (V : Submodule ℝ E) {k : ℕ} {c d : ℝ} {b f : ℕ}

variable {D V} (L : D.Record V n k c b) {w : ℕ → W A n → ℝ}
    (h : D.Wallet (factor E) w)

theorem gain (s g : ℕ) {t : ℝ} (ht : n*D.high ≤ t) (hu : t ≤ m * D.low) :
    Atlas.Route.gainAtStart (atlas L h) s (D.source g m) (D.lens t) ≤ D.budget n g := by
  let μ := indep (D.law n) (D.source g m)
  let f (x : W A n × W A g × W A m) := (atlas L h).start s x.1
  let r (x : W A n × W A g × W A m) := D.report x.1
  have hc : CE μ f r ≤ cellFee E ((finrank ℝ E + 1)^2) :=
    ((maps_fst (D.law n) (D.source g m)).ce _ _).le.trans (start_report L h s)
  have hl := (D.portrait_floor g m ht).trans
    ((mi_mono μ (D.lens t) r f).trans (add_le_add le_rfl hc))
  have hr := D.lens_cost n g m hu
  rw [mi_swap] at hr
  unfold mi at hl hr
  change CE μ f (D.lens t) - CE μ Prod.fst (D.lens t) ≤ _
  unfold budget
  linarith


end SIFS

end SimilarityDimension

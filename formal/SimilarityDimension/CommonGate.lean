import SimilarityDimension.RibbonList

/-! A single good set on the original word law suffices simultaneously for all possible moving arcs. -/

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

variable {D} {H : Subgroup (Spin E)} {z : E} {v : Lead A m} {M η P : ℝ}

variable {q : Law (Lead A m)} {G : W A m → Prop} {qv : Lead A m → W A m → Prop}
    [Nonempty (Fin n)]

lemma Ready.guard (hr : D.Ready m a h) (hC : 0 ≤ C) (hR : 0 ≤ R) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hg : Narrow (D.law m) D.B G (D.aperture (C+finrank ℝ E) R*exp (-h)) P)
    (ht : ∀ V ∈ lines E, ∃ T : W A m → Prop,
      pct (D.law m) (fun w => ¬ T w) ≤ η ∧
      Narrow (D.law m) (D.shadowB V) T (D.slit (C+finrank ℝ E) R*exp (-h)) M) :
    ∃ Good : W A m → Prop,
      pct (D.law m) (fun y => ¬Good y) ≤ 4*pct (D.law m) (fun w => ¬G w) ∧
      ∀ {n : ℕ} [Nonempty (Fin n)] {H : Subgroup (Spin E)} {z : E}, ‖z‖ ≤ R →
      ∀ (arc : ShortArc H z R (2*(C+finrank ℝ E+R)) (exp (-h)) n) (U : Spin E) (B : ℝ),
        (mean (uniform (Fin n)) fun i => pct (D.law m) (fun y =>
          Good y ∧ reaches (D.law m) (D.closeUp a) (exp (-h)) B C
            (D.closeUp a y+U (arc.g i z)))) ≤
        2*(η+crowd E (C+(4*D.radius+R))*(exp B*(M*(n:ℝ)⁻¹*(2*P)))) := by
  obtain ⟨p,hp,hx⟩ := hr.first
  obtain ⟨q,hq,hx'⟩ := hr.second
  have hv : D.Second q (exp (-h)) := ⟨hq,hx'⟩
  have hh := maps_relay (g:=D.joins) (f:=D.joins) hp hq
  obtain ⟨Good,hG,hGood⟩ := pct_gate_event hh (fun w => D.booked G w.2.1)
  refine ⟨Good,hG.trans ?_,fun {n} _ {H} {z} hz arc U B => ?_⟩
  · have hi : pct (indep p (indep q (D.law m))) (fun w => ¬D.booked G w.2.1) =
        pct q (fun i => ¬D.booked G i) := by
      rw [pct_prod]
      dsimp only
      rw [mean_const,pct_prod]
      simp only [pct,mean_const]
    rw [hi]
    linarith only [hv.skipped (G:=G)]
  let L (i : Fin n) (y : W A m) := reaches (D.law m) (D.closeUp a) (exp (-h)) B C
    (D.closeUp a y+U (arc.g i z))
  refine le_trans (mean_mono _ (fun i => hGood (L i))) ?_
  rw [mean_left]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp_rw [pct_prod p (indep q (D.law m))]
  rw [mean_mul (uniform (Fin n)) p (fun i j => pct (indep q (D.law m)) (fun w =>
    D.booked G w.1 ∧ L i (D.joins j (D.joins w.1 w.2))))]
  refine le_trans (mean_le _ fun j hj => ?_) (mean_const _ _).le
  exact Outer.ribbon (X:=D.closeUp a ∘ D.joins j) (hx j hj)
    hv (exp_pos _) hr.unit hC hR hM hP U hz arc hg ht (D.closeUp a) B

end SIFS

end SimilarityDimension

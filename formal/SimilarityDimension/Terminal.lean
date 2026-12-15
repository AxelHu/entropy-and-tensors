import SimilarityDimension.CoarseCost

/-! The terminal cells read the exact maps, and the initial cells know their natural reports up to bounded cost. -/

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

variable (V : Submodule ℝ E) {k : ℕ} {c d : ℝ} {b f : ℕ}

variable {D V} (L : D.Record V n k c b) {w : ℕ → W A n → ℝ}
    (h : D.Wallet (factor E) w)

lemma cell_bounds {j : ℕ} {p : W A n → W A n} (hp : (atlas L h).Cell j p)
    {x y : W A n} (he : p x = p y) :
    D.L x = D.L y ∧ 4^j * D.Gap x y ≤ factor E := by
  have hc := L.reveal x y (hp.1 _ _ he)
  exact ⟨(Prod.mk.inj (Prod.mk.inj hc).1).2,
    D.scaled_gap V hc (hp.2.1 x y he) (hp.2.2 x y he)⟩

theorem terminal {s m : ℕ} (P : (atlas L h).Route s m) :
    ∃ T : ℕ, D.exactH n ≤ (D.law n).H (P.k T) := by
  obtain ⟨S,hS⟩ := enough_shells (D.Gap (n:=n)) (factor E)
  let T := S.sup id + 1
  refine ⟨T,(D.law n).H_mono _ _ ?_⟩
  intro x y e
  obtain ⟨he,hb⟩ := cell_bounds L h (P.cell T) e
  refine D.par_eq _ _ ?_ he
  by_contra hh
  have hxy : 0 < D.Gap x y := norm_pos_iff.mpr (sub_ne_zero.mpr hh)
  have ht : s+T ≤ S.sup id := le_sup (f:=id) (hS x y hxy _ hb)
  unfold T at ht
  omega

theorem start_report (s : ℕ) :
    CE (D.law n) ((atlas L h).start s) D.report ≤ cellFee E ((finrank ℝ E + 1)^2) := by
  let p := (atlas L h).start s
  have hp := (atlas L h).start_cell s
  refine (CE_mono _ p _ D.Q fun x y e hq => Prod.ext (cell_bounds L h hp e).1 hq).trans ?_
  refine reading_fee _ _ D.P fun x y e => ?_
  have hh := cell_bounds L h hp e
  refine (D.gap_shift y x).trans ?_
  have he : D.Gap y x ≤ factor E :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀
      (show (1:ℝ)≤4 by norm_num) (n:=s))).trans hh.2
  simpa only [factor,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using he

end SIFS

end SimilarityDimension

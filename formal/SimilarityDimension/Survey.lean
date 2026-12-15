import SimilarityDimension.Snapshots

/-! Information in any sufficiently long snapshot is charged by extending the natural report. -/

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

variable {t : ℝ} {k : ℕ}

lemma truncated_fee (m k : ℕ) (ht : t ≤ n * D.low) :
    CE (indep (D.law m) (D.law (n+k))) (fun w => D.report (cat w))
      (fun w => D.observe t (cat (w.1,leading n k w.2))) ≤
        cellFee E (finrank ℝ E + 2*D.radius) := by
  let f (w : W A m × W A (n+k)) := D.B (cat (w.1,leading n k w.2))
  refine reading_fee _ _ (fun w => Real.exp t • f w)
    (R := finrank ℝ E + 2*D.radius) fun x y h => ?_
  have hh : t ≤ (↑(m+(n+k)):ℝ) * D.low :=
    ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) D.low_pos.le)
  have h₀ := (D.report_error _ _ h).trans
    (mul_le_mul_of_nonneg_right (D.L_short hh _) (Nat.cast_nonneg _))
  have h₁ := dist_triangle (f y) (D.B (cat y)) (f x)
  have h₂ := dist_triangle (D.B (cat y)) (D.B (cat x)) (f x)
  rw [dist_comm (f y) (D.B (cat y))] at h₁
  simp only [f,dist_eq_norm] at h₁ h₂
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    ←le_inv_mul_iff₀ (Real.exp_pos _), ←Real.exp_neg]
  push_cast
  dsimp [f]
  linarith [D.secondary_error ht x,D.secondary_error ht y]

theorem survey_step (m k : ℕ) (ht : t ≤ n * D.low) :
    D.survey m n t + D.bill (n+k) ≤ D.bill (m+(n+k)) + D.toll := by
  let P := indep (D.law m) (D.law (n+k))
  let X := Prod.fst (α:=W A m) (β:=W A (n+k))
  let g (w : W A m × W A (n+k)) := D.observe t (cat (w.1,leading n k w.2))
  let r (w : W A m × W A (n+k)) := D.report (cat w)
  let s (w : W A m × W A (n+k)) := D.report w.2
  have hi : mi P X g = D.survey m n t :=
    mi_map (maps_pair (D.law m) (D.law (n+k)) (maps_id (D.law m)) (maps_leading D.μ n k)) Prod.fst
      (fun w => D.observe t (cat w))
  have hs : CE P X s = D.bill (n+k) := by
    rw [CE_fst (D.law m) (D.law (n+k)) s]
    exact mean_const (D.law m) (D.bill (n+k))
  have hr : P.H r = D.bill (m+(n+k)) := (maps_cat D.μ m (n+k)).entropy D.report
  have he : CE P (finer X r) s ≤ cellFee E (finrank ℝ E) := by
    rw [CE_on_fst (D.law m) (D.law (n+k)) r s]
    simpa only [mean_const] using mean_mono (D.law m) fun w => D.second_fee w (n+k)
  rw [←hi,←hs,←hr]
  exact prefix_step P X g r s (D.truncated_fee m k ht) he

theorem survey_iterate (m k : ℕ) (ht : t ≤ n * D.low) :
    (k:ℝ) * (D.survey m n t - D.toll) ≤ D.bill (n+k*m) := by
  induction k with
  | zero => simpa using H_ge (D.law n) D.report
  | succ k ih =>
    rw [Nat.succ_mul,show n+(k*m+m) = m+(n+k*m) by omega,Nat.cast_succ]
    linarith [D.survey_step m (k*m) ht]

end SIFS

end SimilarityDimension

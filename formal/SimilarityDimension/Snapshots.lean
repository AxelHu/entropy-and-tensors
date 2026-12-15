import SimilarityDimension.Information

/-! Comparing a natural-scale report to an earlier, truncated observation. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A : Type*} [Fintype A] {m n k : ℕ}

def leading (n k : ℕ) (w : W A (n+k)) := ((Fin.appendEquiv n k).symm w).1

omit [Fintype A] in
@[simp] lemma leading_cat (w : W A n × W A k) : leading n k (cat w) = w.1 :=
  congrArg Prod.fst ((Fin.appendEquiv n k).symm_apply_apply w)

lemma maps_leading (μ : Law A) (n k : ℕ) :
    maps (words μ (n+k)) (words μ n) (leading n k) := by
  intro f
  rw [←maps_cat μ n k]
  simpa only [leading_cat] using maps_fst (words μ n) (words μ k) f

section
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def snap (t : ℝ) (x : E) := bucket (Real.exp t • x)
lemma snap_le {x y : E} {t : ℝ} (h : snap t x = snap t y) :
    ‖x-y‖ ≤ Real.exp (-t) * finrank ℝ E := by
  rw [Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  have e := bucket_bound h
  rwa [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at e
end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : ℝ}
namespace SIFS
variable (D : SIFS A E)

lemma L_short (ht : t ≤ n * D.low) (x : W A n) : D.L x ≤ Real.exp (-t) := by
  rw [←D.exp_neg_ell]
  exact Real.exp_le_exp.mpr (neg_le_neg (ht.trans (D.low_le x)))

lemma head_error (ht : t ≤ n * D.low) (x : W A (n+k)) :
    ‖D.B x - D.B (leading n k x)‖ ≤ Real.exp (-t)*D.radius := by
  obtain ⟨w,rfl⟩ := (Fin.appendEquiv n k).surjective x
  change ‖D.B (cat w) - D.B (leading n k (cat w))‖ ≤ _
  rw [leading_cat]
  exact (D.B_close w).trans (mul_le_mul_of_nonneg_right (D.L_short ht w.1)
    (Nat.cast_nonneg _))

lemma secondary_error (ht : t ≤ n * D.low) (w : W A m × W A (n+k)) :
    ‖D.B (cat w) - D.B (cat (w.1,leading n k w.2))‖ ≤ Real.exp (-t)*D.radius := by
  have h := D.F_dist w.1 (D.B w.2) (D.B (leading n k w.2))
  rw [B_cat,B_cat]
  exact h.trans_le ((mul_le_of_le_one_left (norm_nonneg _) (D.Lone _)).trans
    (D.head_error ht _))

open Module
variable [FiniteDimensional ℝ E]

def observe (t : ℝ) (x : W A n) := snap t (D.B x)

lemma report_error (x y : W A n) (h : D.report x = D.report y) :
    ‖D.B x - D.B y‖ ≤ D.L y * (finrank ℝ E:ℝ) := by
  have he : D.L x = D.L y := (Prod.mk.inj h).1
  rw [D.B_eq x,D.B_eq y,he,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (D.Lpos _)]
  exact mul_le_mul_of_nonneg_left (bucket_bound (Prod.mk.inj h).2) (D.Lpos _).le

def survey (m n : ℕ) (t : ℝ) :=
  mi (indep (D.law m) (D.law n)) Prod.fst (fun w => D.observe t (cat w))

end SIFS

end SimilarityDimension

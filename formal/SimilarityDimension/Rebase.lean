import SimilarityDimension.SpanGuard
import SimilarityDimension.Rotations

/-! Rebasing an affine test on a word does not shrink its coefficients excessively. -/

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
variable {b k : ℕ} {δ B τ : ℝ}


def rebase (p : Param E) (w : W A b) : Param E :=
  (evalAt (D.B w) p, D.L w • (p.2 * mat (D.O w)))

lemma rebase_test (p : Param E) (w : W A b) (z : E) :
    evalAt z (D.rebase p w) = evalAt (D.F w z) p := by
  simp [rebase,evalAt,F,map_add,map_smul,add_assoc]

lemma rebase_norm (p : Param E) (w : W A b) :
    D.L w * ‖p‖ ≤ (1+D.radius:ℝ) * ‖D.rebase p w‖ := by
  let R := ‖D.rebase p w‖
  have ha : ‖evalAt (D.B w) p‖ ≤ R := norm_fst_le (D.rebase p w)
  have he := norm_snd_le (D.rebase p w)
  simp only [rebase,norm_smul,Real.norm_of_nonneg (D.Lpos w).le,op_mul_mat] at he
  change D.L w * ‖p.2‖ ≤ R at he
  have hp : 0 ≤ R := norm_nonneg _
  rw [Prod.norm_def,mul_max_of_nonneg _ _ (D.Lpos w).le]
  refine max_le ?_ (he.trans (le_mul_of_one_le_left hp (by simp)))
  have ht : ‖p.1‖ ≤ R + ‖p.2‖ * D.radius := by
    have hh : p.1 = evalAt (D.B w) p - p.2 (D.B w) := by simp [evalAt]
    nth_rw 1 [hh]
    exact (norm_sub_le _ _).trans (add_le_add ha
      ((p.2.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.Bcap w) (norm_nonneg _))))
  change _ ≤ _*R
  linarith only [mul_le_mul_of_nonneg_left ht (D.Lpos w).le,
    mul_le_of_le_one_left hp (D.Lone w),mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) D.radius)]

def strain (b : ℕ) := b*D.high + D.radius

lemma strain_pos (b : ℕ) : 0 < D.strain b := by
  have hp := D.high_pos
  have hr := D.radius_pos
  unfold strain; positivity

lemma rebase_scale (p : Param E) (w : W A b) :
    exp (-D.strain b) * ‖p‖ ≤ ‖D.rebase p w‖ := by
  have hl : exp (-(b*D.high))*‖p‖ ≤ (1+D.radius:ℝ)*‖D.rebase p w‖ :=
    (mul_le_mul_of_nonneg_right (by rw [←D.exp_neg_ell,exp_le_exp,neg_le_neg_iff];exact D.le_high _)
      (norm_nonneg p)).trans (D.rebase_norm p w)
  rw [strain,neg_add,exp_add,exp_neg (D.radius:ℝ), mul_comm (exp _),mul_assoc,inv_mul_le_iff₀ (exp_pos _)]
  exact hl.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp D.radius]) (norm_nonneg _))

end SIFS

end SimilarityDimension

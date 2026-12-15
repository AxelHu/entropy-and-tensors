import SimilarityDimension.CutPad

/-! The deterministic error from padding a random-length prefix by a sufficiently long fresh tail. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

def dummy := Classical.choice D.letters

lemma ell_step (x : W A n) (m : ℕ) :
    D.ell (SimilarityDimension.front D.dummy (m+1) x) ≤ D.ell (SimilarityDimension.front D.dummy m x)+D.high := by
  rw [ell_eq,Fin.sum_univ_castSucc,ell_eq]
  exact add_le_add (le_of_eq (sum_congr rfl (fun i _ => rfl))) (D.steps _).2

lemma ell_start (x : W A n) : D.ell (SimilarityDimension.front D.dummy 0 x) = 0 := by
  simp [ell_eq]

lemma front_error (ht : t ≤ k * D.low) (h : k ≤ n) (x : W A n) :
    ‖D.B x - D.B (SimilarityDimension.front D.dummy k x)‖ ≤ exp (-t)*D.radius := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨⟨w,z⟩,rfl⟩ := (Fin.appendEquiv k j).surjective x
  change ‖D.B (cat (w,z)) - D.B (SimilarityDimension.front D.dummy k (cat (w,z)))‖ ≤ _
  rw [front_cat]
  exact (D.B_close (w,z)).trans (mul_le_mul_of_nonneg_right (D.L_short ht w)
    (Nat.cast_nonneg _))

lemma pad_error (h : k ≤ n) (x : W A k) (y : W A n) (ht : t ≤ n * D.low) :
    ‖D.F x (D.B y) - D.B (pad x y)‖ ≤ exp (-t)*D.radius := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pad_split D.dummy,B_cat]
  change ‖D.F x (D.B y) - D.F x (D.B (SimilarityDimension.front D.dummy j y))‖ ≤ _
  rw [D.F_dist]
  have hc := D.front_error le_rfl (by omega : j ≤ k+j) y
  refine (mul_le_mul (D.L_short le_rfl x) hc (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [←mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  push_cast at ht
  linarith

lemma pad_scaled (h : k ≤ n) (x : W A k) (y : W A n) (ht : t ≤ n * D.low) :
    ‖exp t • D.F x (D.B y) - exp t • D.B (pad x y)‖ ≤ D.radius := by
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    ←le_div_iff₀' (exp_pos _),div_eq_inv_mul,←exp_neg]
  exact D.pad_error h x y ht

end SIFS

end SimilarityDimension

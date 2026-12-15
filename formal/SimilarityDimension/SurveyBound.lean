import SimilarityDimension.Survey
import SimilarityDimension.Overhead

/-! A horizon-independent bound on the information in a fixed-length prefix. -/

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

theorem survey_bound (m : ℕ) (ht : t ≤ n * D.low) :
    D.survey m n t ≤ m * D.s + D.toll := by
  exact sub_le_iff_le_add.mp
    (repeats m n _ D.s (Fintype.card A) D.toll fun k =>
      (D.survey_iterate m k ht).trans (D.bill_cap _))

def depthH (t : ℝ) (n : ℕ) := (D.law n).H (D.observe t)

theorem division (m n : ℕ) (t : ℝ) :
    D.depthH t (m+n) = D.survey m n t +
      mean (D.law m) (fun x => (D.law n).H (fun y => D.observe t (cat (x,y)))) := by
  rw [depthH,←(maps_cat D.μ m n).entropy,survey,mi_swap,mi,CE_fst,sub_add_cancel]

def loose := cellFee E (finrank ℝ E + 2*D.radius)

lemma depth_short (k : ℕ) (ht : t ≤ n*D.low) :
    D.depthH t n ≤ D.depthH t (n+k) + D.loose := by
  rw [depthH,←(maps_leading D.μ n k).entropy]
  refine H_from _ (D.observe t) _ ?_
  refine reading_fee (D.law (n+k)) (D.observe t)
    (fun w => Real.exp t • D.B (leading n k w)) (R := finrank ℝ E + 2*D.radius) ?_
  intro x y h
  have h₁ := dist_triangle (D.B (leading n k y)) (D.B y) (D.B (leading n k x))
  have h₂ := dist_triangle (D.B y) (D.B x) (D.B (leading n k x))
  rw [dist_comm (D.B (leading n k y)) (D.B y)] at h₁
  simp only [dist_eq_norm] at h₁ h₂
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    ←le_inv_mul_iff₀ (Real.exp_pos _), ←Real.exp_neg]
  push_cast
  linarith [D.head_error ht x,D.head_error ht y,snap_le h]

end SIFS

end SimilarityDimension

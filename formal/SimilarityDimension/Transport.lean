import SimilarityDimension.SurveyBound
import SimilarityDimension.Prices

/-! Changing the observation depth through an affine prefix. -/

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

open Real

lemma transport_dist (x : W A m) (u v : W A n)
    (h : D.observe t u = D.observe t v) (b : ℝ) :
    ‖exp (t+b) • D.B (cat (x,u)) - exp (t+b) • D.B (cat (x,v))‖ ≤
      exp |D.ell x - b| * finrank ℝ E := by
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    D.B_cat,D.B_cat]
  change exp (t+b) * ‖D.F x (D.B u) - D.F x (D.B v)‖ ≤ _
  rw [D.F_dist,←D.exp_neg_ell]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (snap_le h)
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [←mul_assoc,←mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  linarith [neg_le_abs (D.ell x - b)]

lemma transport (x : W A m) (n : ℕ) (t b : ℝ) :
    (D.law n).H (fun u => D.observe (t+b) (cat (x,u))) ≤ D.depthH t n +
    finrank ℝ E * (|D.ell x - b| + log (2*(finrank ℝ E:ℝ)+3)) := by
  refine H_from _ (D.observe t) _ ?_
  have hh := variable_fee (D.law n) (D.observe t) (fun u => exp (t+b) • D.B (cat (x,u)))
    (fun _ => |D.ell x - b|) (fun _ => abs_nonneg _) (Nat.cast_nonneg (finrank ℝ E))
    (fun _ _ e => D.transport_dist x _ _ e b)
  rwa [mean_const] at hh

lemma lift_increment (m : ℕ) {b : ℝ} (ht : t+b ≤ n*D.low) :
    D.depthH (t+b) n ≤ D.depthH t n + m*D.s + (D.toll + D.loose) +
    finrank ℝ E * (mean (D.law m) (fun x => |D.ell x - b|) + log (2*(finrank ℝ E:ℝ)+3)) := by
  have hh := D.depth_short m ht
  rw [Nat.add_comm n m,D.division] at hh
  have hu := mean_mono (D.law m) (fun x => D.transport x n t b)
  rw [mean_add,mean_const,mean_left,mean_add,mean_const] at hu
  linarith [D.survey_bound m ht]

end SIFS

end SimilarityDimension

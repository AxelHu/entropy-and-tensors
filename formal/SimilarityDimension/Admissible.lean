import SimilarityDimension.Delete

/-! Bounded first-block lists at a prescribed center in any quotient. -/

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

variable (V : Submodule ℝ E)

def shadowB (x : W A n) := shadow V (D.B x)

lemma shadow_cat (x : W A m) (y : W A n) : D.shadowB V (cat (x,y)) =
    D.shadowB V x + D.L x • D.O x (D.shadowB (turn V (D.O x)) y) := by
  simp only [shadowB,B_cat,map_add,map_smul,turn_shadow]

lemma admissible {z : E} {t : ℝ} (x : W A m) (y : W A n)
    (h : D.ell x ≤ t) (hz : ‖D.shadowB V (cat (x,y)) - z‖ ≤ Real.exp (-t)) :
    ‖shadow V (D.P x) - (D.L x)⁻¹ • z‖ ≤ D.radius + 1 := by
  rw [P,map_smul,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (D.Lpos _)),
    inv_mul_le_iff₀ (D.Lpos _)]
  have ht : Real.exp (-t) ≤ D.L x :=
    (Real.exp_le_exp.mpr (neg_le_neg h)).trans_eq (D.exp_neg_ell x)
  have hb : ‖shadow V (D.B x) - D.shadowB V (cat (x,y))‖ ≤ D.L x * D.radius := by
    rw [norm_sub_rev,shadowB,←map_sub]
    exact (shadow_bound _ _).trans (D.B_close (x,y))
  have he := dist_triangle (shadow V (D.B x)) (D.shadowB V (cat (x,y))) z
  simp only [dist_eq_norm] at he
  linarith

def listCost := (finrank ℝ E:ℝ) * Real.log (2*(D.radius+1:ℝ)+3)

lemma lists {t : ℝ} (ht : ∀ x : W A m, D.ell x ≤ t) (z : E) :
    ∃ bins : ℝ → Finset (Label E), (∀ l, ((bins l).card:ℝ) ≤ Real.exp D.listCost) ∧
      ∀ (x : W A m) (y : W A n), ‖D.shadowB V (cat (x,y)) - z‖ ≤ Real.exp (-t) →
        D.projectQ V x ∈ bins (D.L x) := by
  choose bins cap hb using fun l : ℝ =>
    near_box (l⁻¹ • z) (show 0 ≤ (D.radius+1:ℝ) by positivity)
  refine ⟨bins,fun l => ?_,fun x y he => hb _ _ (D.admissible V x y (ht x) he)⟩
  rw [listCost,← Real.log_pow,Real.exp_log (by positivity)]
  exact cap _

end SIFS

end SimilarityDimension

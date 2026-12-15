import SimilarityDimension.FineFloor

/-! A translated and rotated view on a finite similarity coding. -/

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

open Real

def scan (U : E ≃ₗᵢ[ℝ] E) (z : E) (t : ℝ) (V : Submodule ℝ E) (w : W A n) :=
  bucket (z + exp t • U (D.shadowB V w))

lemma scan_cat (U : E ≃ₗᵢ[ℝ] E) (z : E) (t : ℝ) (V : Submodule ℝ E)
    (x : W A m) (y : W A n) :
    D.scan U z t V (cat (x,y)) = D.scan (U * D.O x) (z + exp t • U (D.shadowB V x))
      (t - D.ell x) (turn V (D.O x)) y := by
  rw [scan,scan,shadow_cat,map_add,map_smul,smul_add,sub_eq_add_neg,
    exp_add,D.exp_neg_ell,mul_smul,mul_apply,add_assoc]

lemma scan_id (t : ℝ) (x : W A n) :
    D.scan 1 0 t ⊥ x = D.observe t x := by
  simp [scan,shadowB,one_apply,observe,snap]

lemma scan_bound (n : ℕ) (U : E ≃ₗᵢ[ℝ] E) (z : E) {t : ℝ} (ht : t ≤ 0) :
    (D.law n).H (D.scan U z t ⊥) ≤ cellFee E (2*D.radius) := by
  rw [← CE_trivial]
  refine reading_fee _ _ (fun w => z + exp t • U (D.shadowB ⊥ w)) fun x y _ => ?_
  rw [add_sub_add_left_eq_sub,←smul_sub,←map_sub,norm_smul,Real.norm_eq_abs,abs_of_pos
    (exp_pos _),LinearIsometryEquiv.norm_map,shadowB,shadowB,shadow_bot,shadow_bot]
  refine (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr ht)).trans ?_
  push_cast
  exact (norm_sub_le _ _).trans (by linarith [D.Bcap x,D.Bcap y])

lemma scan_small {x y : W A n} {U : E ≃ₗᵢ[ℝ] E} {z : E} {t : ℝ} {V : Submodule ℝ E}
    (h : D.scan U z t V x = D.scan U z t V y) :
    ‖D.shadowB V x - D.shadowB V y‖ ≤ exp (-t)*finrank ℝ E := by
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  have hh := bucket_bound h
  rwa [add_sub_add_left_eq_sub,←smul_sub,←map_sub,norm_smul,Real.norm_eq_abs,abs_of_pos
    (exp_pos _),LinearIsometryEquiv.norm_map] at hh

omit [FiniteDimensional ℝ E] in
lemma turn_bot (U : E ≃ₗᵢ[ℝ] E) : turn (⊥ : Submodule ℝ E) U = ⊥ := by
  ext x
  simp

end SIFS

end SimilarityDimension

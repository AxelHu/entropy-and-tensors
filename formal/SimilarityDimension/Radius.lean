import SimilarityDimension.System

/-! Uniform bounds for all component maps and normalized parameters. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

lemma radius_ex : ∃ R : ℕ, 1 ≤ R ∧ ∀ a, ‖D.b a‖ ≤ (R:ℝ) * (1 - D.r a) := by
  let f a := ‖D.b a‖ / (1 - D.r a)
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  obtain ⟨R,hR⟩ := exists_nat_gt C
  refine ⟨R+1,by omega,fun a => ?_⟩
  rw [←div_le_iff₀ (sub_pos.mpr (D.rlt a))]
  refine (show f a ≤ C from hC (Set.mem_range_self _)).trans ?_
  push_cast
  linarith

def radius := D.radius_ex.choose

lemma radius_pos : 1 ≤ D.radius := D.radius_ex.choose_spec.1

lemma bcap (a : A) : ‖D.b a‖ ≤ (D.radius:ℝ) * (1 - D.r a) := D.radius_ex.choose_spec.2 a

lemma trn_cap (x : List A) : ‖D.trn x‖ ≤ (D.radius:ℝ) * (1 - D.rat x) := by
  induction x with
  | nil => simp [trn,rat]
  | cons a x ih =>
    rw [trn,letter,rat]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (D.rpos a),LinearIsometryEquiv.norm_map]
    linarith [D.bcap a,mul_le_mul_of_nonneg_left ih (D.rpos a).le]

lemma Bcap (x : W A n) : ‖D.B x‖ ≤ (D.radius:ℝ) :=
  (D.trn_cap _).trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (D.Lpos x).le))

lemma Fcap (x : W A n) {z : E} (hz : ‖z‖ ≤ (D.radius:ℝ)) : ‖D.F x z‖ ≤ (D.radius:ℝ) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (D.Lpos x),LinearIsometryEquiv.norm_map]
  have hb : ‖D.B x‖ ≤ (D.radius:ℝ) * (1 - D.L x) := D.trn_cap _
  linarith [mul_le_mul_of_nonneg_left hz (D.Lpos x).le]

lemma B_close (w : W A m × W A n) :
    ‖D.B (cat w) - D.B w.1‖ ≤ D.L w.1 * D.radius := by
  rw [B_cat,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (D.Lpos _),
    LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (D.Bcap _) (D.Lpos _).le

lemma B_eq (x : W A n) : D.B x = D.L x • D.P x := by
  rw [P,smul_inv_smul₀ (D.Lne _)]

lemma P_cat (w : W A m × W A n) :
    D.P (cat w) = (D.L w.2)⁻¹ • D.P w.1 + D.O w.1 (D.P w.2) := by
  simp only [P,L_cat,B_cat,mul_inv_rev,smul_add,map_smul,mul_smul,
    inv_smul_smul₀ (D.Lne _)]

lemma P_scaled (x : W A n) : ‖D.P x‖ ≤ (D.L x)⁻¹ * D.radius := by
  rw [P,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (D.Lpos _))]
  exact mul_le_mul_of_nonneg_left (D.Bcap _) (inv_pos.mpr (D.Lpos _)).le


end SIFS

end SimilarityDimension

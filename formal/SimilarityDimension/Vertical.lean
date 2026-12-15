import SimilarityDimension.Across

/-! The conditional dimension along any line is uniformly below one. -/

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

def side (v : E) (t : ℝ) (x : W A n) := snap t (D.shadowB (line v) x)
def cross (v : E) (b t : ℝ) (x : W A n) := (D.observe (t-b) x, D.side v t x)

lemma scan_side (v : E) (t : ℝ) (x : W A n) :
    D.scan 1 0 t (line v) x = D.side v t x := by
  simp [scan,one_apply,side,snap]

lemma cross_fee (v : E) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    CE (D.law n) (D.observe t) (D.cross v b t) ≤
    cellFee E (finrank ℝ E) + cellFee E (finrank ℝ E) := by
  refine le_trans (CE_pair_le _ _ (D.observe (t-b)) (D.side v t)) (add_le_add ?_ ?_)
  · refine reading_fee _ _ (fun x => exp (t-b) • D.B x) fun x y e => ?_
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (snap_le e) (exp_pos _).le).trans ?_
    rw [←mul_assoc,←exp_add]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith))
  · refine reading_fee _ _ (fun x => exp t • D.shadowB (line v) x) fun x y e => ?_
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),
      ←le_inv_mul_iff₀ (exp_pos _),←exp_neg,shadowB,shadowB,←map_sub]
    exact (shadow_bound _ _).trans (snap_le e)

theorem vertical (hs : D.Strict) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ∀ n : ℕ, ∀ b t : ℝ, D.high ≤ b → b ≤ t → t ≤ n * D.low →
    ∀ v : E, ‖v‖ = 1 →
    CE (D.law n) (D.cross v b t) (D.observe t) ≤ (1-ρ)*b+C := by
  obtain ⟨ρ,hρ,hg⟩ := D.hyperplane_good hs
  obtain ⟨C,hC⟩ := hg.transverse (by
    rintro _ ⟨v,hv,rfl⟩ U
    exact ⟨U.symm v,by rw [LinearIsometryEquiv.norm_map,hv],turn_line _ _⟩)
  obtain ⟨B,_,hB⟩ := D.increment (half_pos hρ)
  let c := cellFee E (finrank ℝ E)
  refine ⟨ρ/2,C+B+(c+c),half_pos hρ,fun n b t hb ht hn v hv => ?_⟩
  have h₁ := hC n b t hb (by linarith [D.high_pos]) hn (line v) ⟨v,hv,rfl⟩ 1 0 0
  have he : (D.scan 1 0 (t-b) ⊥ : W A n → _) = D.observe (t-b) := funext (D.scan_id _)
  have hw : (D.scan 1 0 t (line v) : W A n → _) = D.side v t := funext (D.scan_side _ _)
  rw [he,hw] at h₁
  have h₂ := hB n (t-b) b (D.high_pos.le.trans hb) (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at h₂
  have h₃ := D.cross_fee v n (D.high_pos.le.trans hb) t
  have h₄ := H_swap (D.law n) (D.cross v b t) (D.observe t)
  change CE _ _ (D.cross v b t) ≤ c+c at h₃
  unfold depthH at h₂
  rw [CE] at h₁ h₃ ⊢
  change (D.dim - 1 + ρ)*b-C ≤ (D.law n).H (D.cross v b t) - _ at h₁
  linarith

end SIFS

end SimilarityDimension

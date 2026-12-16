import Staircase.Maps
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Global C¹ maps, with Lipschitz Fréchet derivative. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

open ContinuousLinearMap
noncomputable section

def X : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
def Y : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
def DF : E →L[ℝ] E := (r • X).prod (b • Y)
def DG (x : E) : E →L[ℝ] E := (b • X - r^2 • (vel x.2 • Y)).prod (r • Y)

lemma F_deriv (x : E) : HasFDerivAt F DF x := by
  have h₁ : HasFDerivAt Prod.fst X x := hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd Y x := hasFDerivAt_snd
  exact (h₁.const_smul r).prodMk (HasFDerivAt.const_add (1-b) (h₂.const_smul b))

lemma G_deriv (x : E) : HasFDerivAt G (DG x) x := by
  have h₁ : HasFDerivAt Prod.fst X x := hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd Y x := hasFDerivAt_snd
  have ht := (stair_deriv x.2).comp_hasFDerivAt x h₂
  exact ((HasFDerivAt.const_add (1-b) (h₁.const_smul b)).sub
    (ht.const_smul (r^2))).prodMk (h₂.const_smul r)

lemma DG_lip : LipschitzWith 1 DG := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul,dist_eq_norm_sub]
  apply ContinuousLinearMap.opNorm_le_bound _ dist_nonneg
  intro z
  have hv : |vel x.2 - vel y.2| ≤ dist x y := by
    have e := vel_lip.dist_le_mul x.2 y.2
    rw [NNReal.coe_one,one_mul] at e
    rw [Prod.dist_eq]
    exact e.trans (le_max_right _ _)
  have hz : |z.2| ≤ ‖z‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_right _ _
  change ‖((b*z.1-r^2*(vel x.2*z.2))-(b*z.1-r^2*(vel y.2*z.2)),r*z.2-r*z.2)‖ ≤ _
  rw [show b*z.1-r^2*(vel x.2*z.2)-(b*z.1-r^2*(vel y.2*z.2))
          = -(r^2)*((vel x.2-vel y.2)*z.2) by ring,
       sub_self,Prod.norm_def]
  simp only [Real.norm_eq_abs, abs_zero,abs_mul,abs_neg, abs_pow,abs_of_pos r_pos]
  refine max_le ?_ (mul_nonneg dist_nonneg (norm_nonneg _))
  have h0 : 0 ≤ |(vel x.2-vel y.2)| * |z.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h := mul_le_mul hv hz (abs_nonneg _) dist_nonneg
  unfold r
  linarith

lemma F_regular : ContDiff ℝ 1 F ∧ LipschitzWith 1 (fderiv ℝ F) := by
  have h : fderiv ℝ F = fun _ => DF := funext fun x => (F_deriv x).fderiv
  rw [contDiff_one_iff_fderiv,h]
  refine ⟨⟨fun x => (F_deriv x).differentiableAt,continuous_const⟩,?_⟩
  exact LipschitzWith.of_dist_le_mul fun x y => by simp [dist_nonneg]

lemma G_regular : ContDiff ℝ 1 G ∧ LipschitzWith 1 (fderiv ℝ G) := by
  have h : fderiv ℝ G = DG := funext fun x => (G_deriv x).fderiv
  rw [contDiff_one_iff_fderiv,h]
  exact ⟨⟨fun x => (G_deriv x).differentiableAt,DG_lip.continuous⟩,DG_lip⟩
end

end Staircase

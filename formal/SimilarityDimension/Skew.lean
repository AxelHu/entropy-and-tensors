import SimilarityDimension.Secants
import Mathlib.Analysis.Matrix.Spectrum

/-! Tangent operators of compact rotation groups are skew adjoint. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

open ContinuousLinearMap

lemma Jet.skew (h : Jet K X) :
    ContinuousLinearMap.adjoint X = -X := by
  obtain ⟨u,a,Z,_,ha,hb,hd,he⟩ := h.secants
  let B (n : ℕ) := ContinuousLinearMap.adjoint (Z n)
  have hB : Tendsto B atTop (𝓝 (ContinuousLinearMap.adjoint X)) :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp hd
  have eq (n : ℕ) : B n + Z n + a n • (B n * Z n) = 0 := by
    have hi : ContinuousLinearMap.adjoint (mat (u n)) * mat (u n) = 1 :=
      (congrArg (· * mat (u n)) (u n).adjoint_eq_symm).trans (invmat_mat _)
    have ho : ContinuousLinearMap.adjoint (1:Op E) = 1 :=
      (1:Spin E).adjoint_eq_symm
    rw [he n,map_add,ho,map_smulₛₗ] at hi
    change (1+a n • B n)*(1+a n • Z n) = 1 at hi
    have hz : a n • (B n + Z n + a n • (B n * Z n)) = 0 := by
      simp only [add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm] at hi
      simp only [smul_add]
      exact add_left_cancel (a:=1) (by simpa only [smul_add, add_assoc,add_zero] using hi)
    exact (smul_eq_zero.mp hz).resolve_left (ha n).ne'
  have hh := (hB.add hd).add (hb.smul (hB.mul hd))
  have hl : ContinuousLinearMap.adjoint X + X = 0 := by
    simpa only [zero_smul,add_zero] using tendsto_nhds_unique hh
      ((tendsto_const_nhds (x:=(0:Op E))).congr (fun n => (eq n).symm))
  exact eq_neg_of_add_eq_zero_left hl

lemma Jet.skew_linear (h : Jet K X) : LinearMap.adjoint X.toLinearMap = -X.toLinearMap := by
  have hi := LinearMap.adjoint_toContinuousLinearMap X.toLinearMap
  change LinearMap.toContinuousLinearMap (LinearMap.adjoint X.toLinearMap) =
    ContinuousLinearMap.adjoint X at hi
  rw [h.skew] at hi
  exact congrArg (fun Z : Op E => Z.toLinearMap) hi

end SimilarityDimension

import DiagonalDimension.FramePressure
import DiagonalDimension.Aperture

/-! Marginal second moments of the independently transformed copies. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

variable (B : Finset (List A)) {Γ : Type*} [Fintype Γ] (ν : Law Γ) (Z : Γ → I → ℝ)

def quad := ∑ i : I, ∑ w : B, D.invR w.1 i ^ 2
def frameCost := D.quad B * Fintype.card B

lemma quad_nn : 0 ≤ D.quad B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma frameCost_nn : 0 ≤ D.frameCost B :=
  mul_nonneg (D.quad_nn B) (Nat.cast_nonneg _)

omit [Fintype Γ] in
lemma combine_sq (u v : B → Γ) (i : I) :
    (D.combine B Z u i - D.combine B Z v i)^2 ≤
      D.quad B * ∑ w : B, (Z (u w) i - Z (v w) i)^2 := by
  simp only [combine,tally,sum_apply,D.copy_val,←sum_sub_distrib,←mul_sub]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun w : B => D.invR w.1 i)
    (fun w => Z (u w) i - Z (v w) i)).trans ?_
  exact mul_le_mul_of_nonneg_right (single_le_sum
    (f:=fun i => ∑ w : B, D.invR w.1 i ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem combine_cap (i : I) :
    axisV (iid B ν) (D.combine B Z) i ≤ D.frameCost B * axisV ν Z i := by
  refine (mean_mono (indep (iid B ν) (iid B ν))
    (fun p => D.combine_sq B Z p.1 p.2 i)).trans_eq ?_
  have he (w : B) : maps (iid B ν) ν (fun x => x w) := fun f => iid_one ν f w
  have hh (w : B) := maps_pair _ _ (he w) (he w) (fun p => (Z p.1 i - Z p.2 i)^2)
  rw [mean_left,mean_sum]
  simp only [hh,sum_const,nsmul_eq_mul,card_univ,frameCost,mul_assoc]
  rfl

end DIFS

end DiagonalDimension

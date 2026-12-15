import SteinerMatching.Weights
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Module

/-! The rank estimate in a Euclidean space by expansion in any orthonormal basis. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

variable [Fintype ι]

def quad (w : ι → ℝ) (x : ι → E) := ∑ i, w i*‖x i‖^2
def energy (w : ι → ℝ) (x : ι → E) := ∑ i, ∑ j, w i*w j*⟪x i,x j⟫^2
def cov (w : ι → ℝ) (x : ι → E) (v : E) := ∑ i, (w i*⟪v,x i⟫) • x i

lemma cov_inner (w : ι → ℝ) (x : ι → E) (u v : E) :
    ⟪cov w x u,v⟫ = ∑ i, w i*⟪u,x i⟫*⟪x i,v⟫ := by
  simp only [cov,sum_inner,real_inner_smul_left]

lemma cov_norm (w : ι → ℝ) (x : ι → E) (u : E) :
    ‖cov w x u‖^2 = ∑ i, ∑ j,
      (w i*w j*⟪x i,x j⟫)*(⟪x i,u⟫*⟪u,x j⟫) := by
  rw [← real_inner_self_eq_norm_sq]
  unfold cov
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (x i) u,real_inner_comm (x i) (x j)]
  ring

variable {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E)
include b
lemma trace_square (w : ι → ℝ) (x : ι → E) :
    ∑ l, ‖cov w x (b l)‖^2 = energy w x := by
  simp only [cov_norm]
  rw [sum_comm]
  unfold energy
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,b.sum_inner_mul_inner]
  ring

lemma trace_linear (w : ι → ℝ) (x : ι → E) :
    ∑ l, ⟪cov w x (b l),b l⟫ = quad w x := by
  simp only [cov_inner]
  rw [sum_comm]
  unfold quad
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ l, w i*⟪b l,x i⟫*⟪x i,b l⟫ = w i*(⟪x i,b l⟫*⟪b l,x i⟫) :=
    fun _ => by ring
  rw [sum_congr rfl (fun l _ => h l),← mul_sum,b.sum_inner_mul_inner,real_inner_self_eq_norm_sq]

lemma trace_rank (w : ι → ℝ) (x : ι → E) :
    quad w x ^2 ≤ Fintype.card κ * energy w x := by
  rw [← trace_linear b,← trace_square b]
  have h := cauchy univ (fun _ : κ => 1) (fun l => ‖cov w x (b l)‖^2)
    (fun l => ⟪cov w x (b l),b l⟫) (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _)
    (fun l _ => by
      rw [one_mul]
      have hx := norm_inner_le_norm (𝕜:=ℝ) (cov w x (b l)) (b l)
      rw [b.norm_eq_one, mul_one,Real.norm_eq_abs] at hx
      exact sq_le_sq.mpr (hx.trans (le_abs_self _)))
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using h

end SteinerMatching

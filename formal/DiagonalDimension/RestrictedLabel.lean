import DiagonalDimension.ProjectionRate
import DiagonalDimension.Submodular

/-! The rate is exactly that of the restricted affine maps, with no surplus linear labels. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I)

def restriction (x : W A n) := (keep S (D.L x),D.X S x)

omit [Fintype I] in
lemma restriction_le (n : ℕ) :
    (D.law n).H (D.restriction S) ≤ D.E S n :=
  (D.law n).H_mono _ _ fun _ _ he =>
    Prod.ext (congrArg (keep S) (Prod.mk.inj he).1) (Prod.mk.inj he).2

omit [Fintype I] in
lemma restriction_ge (n : ℕ) :
    D.E S n ≤ (D.law n).H (D.restriction S) + (Fintype.card A:ℝ) * Real.log (n+1) := by
  refine le_trans ((D.law n).H_mono (D.label S) (finer (D.restriction S) D.L) ?_)
    ((H_pair_le _ _ _).trans (add_le_add_right (D.type_cost n _) _))
  intro x y he
  exact Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj (Prod.mk.inj he).1).2

open Filter Topology

omit [Fintype I] in
theorem restriction_limit :
    Tendsto (fun n : ℕ => (D.law n).H (D.restriction S) / n) atTop (𝓝 (D.R S)) := by
  have hh := (D.E_limit S).sub (log_zero.const_mul (Fintype.card A:ℝ))
  rw [mul_zero,sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh (D.E_limit S) (fun n => ?_)
    (fun n => div_le_div_of_nonneg_right (D.restriction_le S n) (Nat.cast_nonneg n))
  rw [←mul_div_assoc,←sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (D.restriction_ge S n))
    (Nat.cast_nonneg n)

omit [Fintype I] in
lemma R_empty : D.R ∅ = 0 := by
  refine tendsto_nhds_unique (D.restriction_limit ∅) ?_
  have hh (n : ℕ) : D.restriction ∅ (n:=n) = fun _ => (0,0) := by
    funext x
    simp [restriction,X]
  simp_rw [hh,H_const,zero_div]
  exact tendsto_const_nhds

lemma s_empty : D.s ∅ = 0 := (D.s_exact ∅).trans_eq D.R_empty |>.antisymm (D.s_nn ∅)

end DIFS

end DiagonalDimension

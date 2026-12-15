import SimilarityDimension.Rate
import SimilarityDimension.Prices
import SimilarityDimension.Shadow

/-! The rank tariff for deleting an arbitrary subspace from a natural observation. -/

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

def projectQ (w : W A n) := bucket (shadow V (D.P w))
def proj (n : ℕ) := CE (D.law n) D.L (D.projectQ V)
def fiberQ (w : W A n) := bucket (V.orthogonalProjection (D.P w))

@[simp] lemma proj_bot (n : ℕ) : D.proj ⊥ n = D.reading n := by
  unfold proj reading
  congr 1
  funext x
  simp [projectQ,Q]

@[simp] lemma proj_top (n : ℕ) : D.proj ⊤ n = 0 := by
  refine CE_zero _ _ _ fun x y _ => ?_
  simp [projectQ]

lemma proj_nn (n : ℕ) : 0 ≤ D.proj V n := CE_nn _ _ _

lemma proj_cap (n : ℕ) : D.proj V n ≤ n * D.h := by
  refine ((CE_le _ _ _).trans ((D.law n).H_mono _ id ?_)).trans_eq (words_H D.μ D.pos n)
  exact fun _ _ e => congrArg _ e

lemma fiber_fee (n : ℕ) :
    CE (D.law n) D.L (D.fiberQ V) ≤
      finrank ℝ V * (n*D.chi + Real.log (2*(2*D.radius)+3)) := by
  rw [←D.ell_mean n]
  refine variable_fee _ _ (fun x => V.orthogonalProjection (D.P x)) _ D.ell_nn
    (C := 2*D.radius) (by positivity) fun x y he => ?_
  rw [exp_ell]
  have b := (V.norm_orthogonalProjection_apply_le _).trans (D.P_scaled y)
  rw [he] at b
  refine (norm_sub_le _ _).trans ?_
  linarith [(V.norm_orthogonalProjection_apply_le _).trans (D.P_scaled x)]

lemma fiber_bound (x y : W A n) (hv : D.projectQ V y = D.projectQ V x)
    (hw : D.fiberQ V y = D.fiberQ V x) :
    ‖D.P y - D.P x‖ ≤ ((2*finrank ℝ E:ℕ):ℝ) := by
  have h₁ : ‖V.starProjection (D.P y) - V.starProjection (D.P x)‖ ≤ finrank ℝ V :=
    bucket_bound hw
  have h₂ := bucket_bound hv
  have he : D.P y - D.P x = V.starProjection (D.P y) - V.starProjection (D.P x) +
      (shadow V (D.P y) - shadow V (D.P x)) := by
    rw [sub_add_sub_comm,split_shadow,split_shadow]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  push_cast
  have h : (finrank ℝ V:ℝ) ≤ finrank ℝ E := by exact_mod_cast V.finrank_le
  linarith

def loss :=
  finrank ℝ E * Real.log (2*(2*D.radius)+3) + cellFee E (2*finrank ℝ E)

omit [FiniteDimensional ℝ E] in
lemma loss_nn : 0 ≤ D.loss := by
  unfold loss
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
    linarith [Nat.cast_nonneg (α:=ℝ) D.radius]))) (cellFee_nn _)

theorem deletion (n : ℕ) :
    D.reading n ≤ D.proj V n + n * (finrank ℝ V * D.chi) + D.loss := by
  have h := reading_fee (D.law n) (finer (D.projectQ V) (D.fiberQ V)) D.P
    (R := 2*finrank ℝ E) (fun x y e => D.fiber_bound V x y (Prod.mk.inj e).1 (Prod.mk.inj e).2)
  have h₁ := CE_upper (D.law n) D.Q D.L _ h
  have h₂ := CE_pair_le (D.law n) D.L (D.projectQ V) (D.fiberQ V)
  have h₃ := D.fiber_fee V n
  have h₄ := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr V.finrank_le)
    (Real.log_nonneg (show 1 ≤ 2*(2*(D.radius:ℝ))+3 by linarith [Nat.cast_nonneg (α:=ℝ) D.radius]))
  unfold proj loss reading
  linarith


end SIFS

end SimilarityDimension

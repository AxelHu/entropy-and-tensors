import SimilarityDimension.Calibration

/-! The upper cutoff grows only logarithmically, even if the number of effective scales has a high polynomial degree. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open SimilarityOverlap Real

variable {τ : ℝ} {a r n d M : ℕ}

namespace Calibration
variable (P : Calibration τ M)

def band (d n : ℕ) : Band where
  a := P.a
  lo := P.r
  hi := P.r+⌈2*d*log ((n:ℝ)+3)⌉₊
  δ := 1
  u := P.u
  t := τ
  base := zero_lt_one
  price := P.price
  floor := P.floor
  order := Nat.le_add_right _ _
  far := by
    rw [one_mul]
    exact_mod_cast (show 1 ≤ P.r + _ from (Nat.le_trans (by decide : 1 ≤ 2)
      P.floor).trans (Nat.le_add_right _ _))
  gap := P.gap
  below := P.below
  above := P.above
  long := P.long
  decay := P.decay

def reach (d : ℕ) := (P.a:ℝ) * (P.r+2*(d:ℝ)+1)

theorem pass {k : ℕ} (h : k ∈ (P.band d n).levels) :
    M ≤ P.a*k ∧ Even (P.a*k) ∧
      (↑(P.a*k):ℝ) ≤ P.reach d * (1+log ((n:ℝ)+3)) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  refine ⟨P.large.trans (Nat.mul_le_mul_left _ hl), P.even.mul_right _,?_⟩
  rw [reach,Nat.cast_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hu).trans ?_) (Nat.cast_nonneg _)
  change (↑(P.r+⌈2*d*log ((n:ℝ)+3)⌉₊):ℝ) ≤ _
  have he : 0 ≤ log ((n:ℝ)+3) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [Nat.cast_add]
  have ha := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2*d*log ((n:ℝ)+3) by positivity)
  nlinarith [Nat.cast_nonneg (α:=ℝ) P.r,Nat.cast_nonneg (α:=ℝ) d]

lemma tiny (b : ℕ) : ((n:ℝ)+3)^d * (P.band d n).tiny b ≤ 2*b := by
  let h := ((P.band d n).hi:ℝ)
  have he : 2*d*log ((n:ℝ)+3) ≤ h := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (Nat.le_add_left _ _))
  change _ * (1*h*exp (-(1*h))*b) ≤ _
  rw [one_mul,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hh : h ≤ 2*exp (h/2) := by linarith [add_one_le_exp (h/2)]
  have hz : ((n:ℝ)+3)^d ≤ exp (h/2) := by
    rw [←log_le_iff_le_exp (by positivity),log_pow]
    linarith
  refine (mul_le_mul hz (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
    (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc 2,←exp_add,mul_left_comm,←exp_add,show h/2+(h/2+-h) = 0 by ring,exp_zero,mul_one]

end Calibration

end SimilarityDimension

import DiagonalDimension.Potential

/-! The whole scale-path budget before averaging over the letter colors. -/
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

variable (S : Finset I)

def allowance (A I : Type*) [Fintype A] [Fintype I] :=
    (Fintype.card I:ℝ)*(2*Real.log (Fintype.card A)/Real.log 2)

include D in
lemma allowance_nn : 0 ≤ allowance A I := by
  letI := D.nonempty
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg zero_le_two
    (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))) (Real.log_nonneg one_le_two))

include D in
lemma rate_bound (ν : Law (W A n)) (a : ℕ) :
    (Fintype.card I:ℝ) * (AffineOverlap.budget a * AffineOverlap.rate ν) ≤
      allowance A I * AffineOverlap.budget a * n := by
  letI := D.nonempty
  have h : ν.H id ≤ (n:ℝ)*Real.log (Fintype.card A) := by
    refine (ν.H_bound id).trans_eq ?_
    simp [W,Real.log_pow]
  unfold allowance AffineOverlap.rate
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two)
      (Real.log_nonneg one_le_two)) (AffineOverlap.budget_nn a)) (Nat.cast_nonneg _)) ?_
  exact le_of_eq (by ring)

variable {M : ℕ} (p : ScalePath I M) (ε : ℝ)

lemma stake_upper (n H : ℕ) :
    D.stake S ε p n H ≤ allowance A I * AffineOverlap.budget 0 * n := by
  rw [stake_eq]
  refine (mean_mono _ fun x => ((p.ladder (D.P S) ε).upper (D.fiber x) H).trans
    (D.rate_bound _ 0)).trans_eq (mean_const _ _)

lemma fiber_bill (m a H : ℕ) (he : (p.ladder (D.P S (n:=n)) ε).Ends (D.P S) H)
    (x : W A n) :
    (m:ℝ) * (D.fiber x).H (D.P S) ≤
      (m:ℝ) * (D.fiber x).H (tags (fun y i => D.P S y i / ε)) +
      n * (Fintype.card A:ℝ) * Real.log (m+1) + unitCost m M *
        (allowance A I * AffineOverlap.budget a * n +
          2^a * (p.ladder (D.P S (n:=n)) ε).weight (D.fiber x) H) :=
  (window_lower (D.fiber x) (D.P S) m a ε p H he).trans
    (add_le_add (add_le_add_right (D.sum_code S m x) _)
      (mul_le_mul_of_nonneg_left (add_le_add_left (D.rate_bound _ _) _) (unitCost_nn _ _)))

end DIFS

end DiagonalDimension

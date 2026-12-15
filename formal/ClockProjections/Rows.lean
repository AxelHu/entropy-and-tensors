import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Finite diagonal clocks. Slots may use complex coordinates, including conjugate pairs. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

abbrev Row (I : Type*) := I → ℂ
abbrev Frame (I : Type*) := I → Row I

def evalR (v x : Row ι) : ℂ := ∑ i, v i * x i

def fit (B : Frame ι) (x : Row ι) : Row ι := fun i => evalR (B i) x

def error (B : Frame ι) (x : Row ι) : Row ι := fun i => x i - fit B x i

def pull (B : Frame ι) (v : Row ι) : Row ι := fun j => ∑ i, v i * B i j

def defect (B : Frame ι) (D : Row ι) (i : ι) : Row ι :=
  fun j => B i j * (D i - D j)

def mask (S : Finset ι) (x : Row ι) : Row ι := fun i => if i ∈ S then x i else 0

def cross (B : Frame ι) (S : Finset ι) : Frame ι :=
  fun i j => (if i ∈ S then B i j else 0) - (if j ∈ S then B i j else 0)

def Small (v : Row ι) (P : ℝ) : Prop := ∀ i, ‖v i‖ ≤ P

def Free (B : Frame ι) (J : Finset ι) : Prop := ∀ i j, j ∉ J → B i j = 0

omit [Fintype ι] in
lemma Small.mono {v : Row ι} {P Q : ℝ} (h : Small v P) (h' : P ≤ Q) :
    Small v Q := fun i => (h i).trans h'

lemma eval_fit (B : Frame ι) (v x : Row ι) :
    evalR v (fit B x) = evalR (pull B v) x := by
  simp only [fit, evalR, pull, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma eval_residual (B : Frame ι) (v x : Row ι) :
    evalR (pull B v) x = evalR v x - evalR v (error B x) := by
  rw [← eval_fit]
  simp only [evalR, error, mul_sub, sum_sub_distrib, sub_sub_cancel]

lemma defect_eq (B : Frame ι) (D x : Row ι) (i : ι) :
    evalR (defect B D i) x = error B (D*x) i - D i * error B x i := by
  simp only [error, fit, defect, evalR, Pi.mul_apply, mul_sub, sub_mul, sum_sub_distrib,
    mul_sum]
  rw [sub_sub_sub_cancel_left]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => by ring

lemma fit_cross (B : Frame ι) (S : Finset ι) (x : Row ι) (i : ι) :
    fit (cross B S) x i = mask S (fit B x) i - fit B (mask S x) i := by
  by_cases hi : i ∈ S <;>
    simp [fit, evalR, cross, mask, hi, sub_mul, sum_sub_distrib, ite_mul, mul_ite]

lemma masking (B : Frame ι) (S : Finset ι) (v x : Row ι) :
    evalR v (mask S x) = evalR v (mask S (error B x)) +
      evalR (pull B v) (mask S x) + evalR v (fit (cross B S) x) := by
  rw [← eval_fit]
  simp only [evalR, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [fit_cross]
  by_cases hi : i ∈ S <;> simp [mask, hi, error]
  ring

omit [Fintype ι] in
lemma mask_small {v : Row ι} {P : ℝ} (hv : Small v P) (hp : 0 ≤ P)
    (S : Finset ι) : Small (mask S v) P := by
  intro i
  by_cases hi : i ∈ S
  · simpa only [mask, if_pos hi] using hv i
  · simpa only [mask, if_neg hi, norm_zero] using hp

lemma eval_bound {v x : Row ι} {P Q M : ℝ} (hv : Small v P) (hx : Small x Q)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hc : (Fintype.card ι : ℝ) ≤ M) :
    ‖evalR v x‖ ≤ M * (P * Q) := by
  apply (norm_sum_le _ _).trans
  have hh := sum_le_card_nsmul (univ : Finset ι) (fun i => ‖v i * x i‖) (P*Q)
    (fun i _ => by simp only [norm_mul];exact mul_le_mul (hv i) (hx i) (norm_nonneg _) hp)
  rw [nsmul_eq_mul, card_univ] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg hp hq))

end ClockProjections

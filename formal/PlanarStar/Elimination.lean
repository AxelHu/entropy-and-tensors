import PlanarStar.Condense
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset Matrix
namespace PlanarStar
set_option maxHeartbeats 900000

def block (n : ℕ) (m : ZArray) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => m i j

private def pivot (n : ℕ) (m : ZArray) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else 0)
    else if j = 0 then -m i 0 else if i = j then m 0 0 else 0

private lemma pivot_det (n : ℕ) (m : ZArray) :
    (pivot n m).det = (m 0 0)^n := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have h : (pivot n m).submatrix Fin.succ Fin.succ = m 0 0 • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    by_cases hij : i = j <;> simp [pivot, hij]
  simp only [Fin.succAbove_zero, h, det_smul, det_one, Fintype.card_fin]
  simp [pivot]

private lemma pivot_tail (n : ℕ) (m : ZArray) (i : Fin n) (j : Fin (n+1)) :
    (pivot n m * block (n+1) m) i.succ j =
      -(m (i.val+1) 0) * m 0 j.val + m 0 0 * m (i.val+1) j.val := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, pivot, block, ite_mul]

private lemma condense_det (n : ℕ) (m : ZArray) :
    (m 0 0)^n * (block (n+1) m).det = m 0 0 * (block n (condense m)).det := by
  rw [← pivot_det, ← det_mul, det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (pivot n m * block (n+1) m) 0 0 = m 0 0 := by
    simp [Matrix.mul_apply, pivot, block]
  have ht : (pivot n m * block (n+1) m).submatrix Fin.succ Fin.succ = block n (condense m) := by
    ext i j
    rw [submatrix_apply, pivot_tail]
    simp only [block, of_apply, condense, Fin.val_succ]
    ring
  have hz (i : Fin n) : (pivot n m * block (n+1) m) i.succ 0 = 0 := by
    rw [pivot_tail]
    simp [mul_comm]
  simp [Fin.succAbove_zero, ht, hz, h0]

private lemma rowOK_spec {m : ZArray} {p : ℤ} {i n j : ℕ}
    (h : rowOK m p i n = true) (hj : j < n) : p ∣ condense m i j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact ih h.1 hj
    · exact Int.dvd_iff_emod_eq_zero.mpr h.2

private lemma allOK_spec {m : ZArray} {p : ℤ} {i n l j : ℕ}
    (h : allOK m p n l = true) (hi : i < l) (hj : j < n) : p ∣ condense m i j := by
  induction l with
  | zero => omega
  | succ l ih =>
    simp only [allOK, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · exact ih h.1 hi
    · exact rowOK_spec h.2 hj

/-- Success certifies the actual integer determinant, not its residue. -/
theorem run_eq_det (n : ℕ) (m : ZArray) (p : ℤ) (h : run n m p ≠ 0) :
    (block (n+1) m).det = p^n * run n m p := by
  induction n generalizing m p with
  | zero => rw [det_fin_one, pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [run] at h ⊢
    split at h <;> rename_i hp
    · exact (h rfl).elim
    rw [if_neg hp]
    simp at hp
    split at h <;> rename_i hd
    case isFalse => exact (h rfl).elim
    rw [if_pos hd]
    let m' : ZArray := fun i j => condense m i j / p
    have hd' : block (n+1) (condense m) = p • block (n+1) m' := by
      ext i j
      apply (Int.mul_ediv_cancel' (allOK_spec hd i.isLt j.isLt)).symm
    have he := condense_det (n+1) m
    rw [hd', det_smul, Fintype.card_fin, ih m' (m 0 0) h] at he
    apply mul_left_cancel₀ (pow_ne_zero (n+1) hp.2)
    rw [he]
    ring

end PlanarStar

import PlanarStar.Elimination
import Mathlib.Data.Real.Basic
/-! Fraction-free Sylvester criterion. -/
noncomputable section
namespace PolygonStar.Sylvester
open Finset Matrix
set_option maxHeartbeats 1300000

abbrev Grid := ℕ → ℕ → ℝ
def condense (m : Grid) (i j : ℕ) := m 0 0*m (i+1) (j+1)-m (i+1) 0*m 0 (j+1)

def block (n : ℕ) (m : Grid) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => m i j

private def pivot (n : ℕ) (m : Grid) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else 0)
    else if j = 0 then -m i 0 else if i = j then m 0 0 else 0

private lemma pivot_det (n : ℕ) (m : Grid) :
    (pivot n m).det = (m 0 0)^n := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have h : (pivot n m).submatrix Fin.succ Fin.succ = m 0 0 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [pivot, hij]
  simp only [Fin.succAbove_zero, h, det_smul, det_one, Fintype.card_fin]
  simp [pivot]

private lemma pivot_tail (n : ℕ) (m : Grid) (i : Fin n) (j : Fin (n+1)) :
    (pivot n m * block (n+1) m) i.succ j =
      -(m (i.val+1) 0) * m 0 j.val + m 0 0 * m (i.val+1) j.val := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, pivot, block, ite_mul]

private lemma condense_det (n : ℕ) (m : Grid) :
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

private lemma squares {n : ℕ} (m : Grid) (h : ∀ i < n+1, m i 0 = m 0 i)
    (v : Fin (n+1) → ℝ) :
    m 0 0 * (∑ i : Fin (n+1), ∑ j : Fin (n+1), m i j * v i * v j) =
      (m 0 0 * v 0 + ∑ i : Fin n, m 0 (i.val+1) * v i.succ)^2 +
        ∑ i : Fin n, ∑ j : Fin n, condense m i j * v i.succ * v j.succ := by
  have hm (i : Fin n) : m (i.val+1) 0 = m 0 (i.val+1) := h _ (Nat.succ_lt_succ i.isLt)
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, sum_add_distrib, condense, hm]
  have h1 : (∑ i : Fin n, m 0 (i.val+1)*v 0*v i.succ) =
      v 0 * ∑ i : Fin n, m 0 (i.val+1)*v i.succ := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      (m 0 0*m (i.val+1) (j.val+1)-m 0 (i.val+1)*m 0 (j.val+1))*v i.succ*v j.succ) =
      m 0 0 * (∑ i : Fin n, ∑ j : Fin n, m (i.val+1) (j.val+1)*v i.succ*v j.succ) -
      (∑ i : Fin n, m 0 (i.val+1)*v i.succ)^2 := by
    rw [pow_two, sum_mul]
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1,h2,← sum_mul]
  ring

theorem nonneg {n : ℕ} (m : Grid) (hs : ∀ i < n, ∀ j < n, m i j = m j i)
    (hd : ∀ i < n, 0 < (block (i+1) m).det) (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, m i j * v i * v j := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have h : 0 < m 0 0 := by
      have h0 := hd 0 n.succ_pos
      rw [det_fin_one] at h0
      exact h0
    have hc (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
        condense m i j = condense m j i := by
      unfold condense
      rw [hs (i+1) (Nat.succ_lt_succ hi) _ (Nat.succ_lt_succ hj), hs (i+1) (Nat.succ_lt_succ hi)
        0 n.succ_pos, hs (j+1) (Nat.succ_lt_succ hj) 0 n.succ_pos, mul_comm (m 0 (i+1))]
    have hp (i : ℕ) (hi : i < n) : 0 < (block (i+1) (condense m)).det := by
      have he := mul_pos (pow_pos h (i+1)) (hd (i+1) (Nat.succ_lt_succ hi))
      rw [condense_det] at he
      exact pos_of_mul_pos_right he h.le
    refine nonneg_of_mul_nonneg_right ?_ h
    rw [squares m (fun i hi => hs i hi 0 n.succ_pos)]
    exact add_nonneg (sq_nonneg _) (ih _ hc hp fun i => v i.succ)

end PolygonStar.Sylvester

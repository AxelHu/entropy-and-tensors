import SlopeClouds.Packet

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {v t s : ℝ} {p j i l : ℕ}

lemma denom_two (hj : apt v p j) : denom v ≤ 2 :=
  (denom_hi hj.1.1.le).trans (by linarith [hj.1.2])

lemma row_error (hj : apt v p j) (i : ℕ) (ht : t ∈ C) :
    0 ≤ (pointAt v p j i t-center v p j)*denom v - ((i:ℝ)+t)*q (7*p) ∧
    (pointAt v p j i t-center v p j)*denom v - ((i:ℝ)+t)*q (7*p) ≤ q (7*p) := by
  rw [reading,add_sub_cancel_left,q_52]
  have h := dot_mem (2*p) i (C_mem ht)
  have h₀ := mul_nonneg hj.2.2.1 (q_pos (5*p)).le
  refine ⟨mul_nonneg h₀ h.1,(mul_le_of_le_one_right h₀ h.2).trans ?_⟩
  rw [mul_comm (q _)]
  exact mul_le_mul_of_nonneg_right hj.2.2.2 (q_pos _).le

lemma row_far (hj : apt v p j) (ht : t ∈ C) (hs : s ∈ C) (hil : i < l) :
    2*q (7*p) < dist (pointAt v p j (16*i) t) (pointAt v p j (16*l) s) := by
  have h₁ := (row_error hj (16*i) ht).2
  have h₂ := (row_error hj (16*l) hs).1
  push_cast at h₁ h₂
  have hu : 16*(i:ℝ)+t+15 ≤ 16*(l:ℝ)+s := by
    linarith [show (i:ℝ)+1 ≤ l by exact_mod_cast hil,(C_mem ht).2,(C_mem hs).1]
  have h₃ := mul_le_mul_of_nonneg_right hu (q_pos (7*p)).le
  rw [Real.dist_eq]
  apply lt_of_lt_of_le _ (neg_le_abs _)
  apply (mul_lt_mul_iff_left₀ (denom_pos v)).mp
  linarith [q_pos (7*p),mul_le_mul_of_nonneg_left (denom_two hj) (q_pos (7*p)).le]

lemma other_row (hj : apt v p j) (ht : t ∈ C) (hs : s ∈ C) (hil : i ≠ l) :
    2*q (7*p) < dist (pointAt v p j (16*i) t) (pointAt v p j (16*l) s) := by
  rcases lt_or_gt_of_ne hil with h|h
  · exact row_far hj ht hs h
  · rw [dist_comm]
    exact row_far hj hs ht h

lemma within_row (hj : apt v p j) (i : ℕ) (t s : ℝ) :
    q (7*p) * |t-s| ≤ 2*dist (pointAt v p j i t) (pointAt v p j i s) := by
  rw [Real.dist_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (denom_two hj) (abs_nonneg _))
  rw [mul_comm (denom _),read_gap]
  have e : ((i:ℝ)+t-i-s)*q (7*p)+(v-slope p j)*q (5*p)*
      (dot (2*p) i t - dot (2*p) i s) = (1+(v-slope p j))*q (7*p)*(t-s) := by
    rw [q_52]
    unfold dot
    ring
  rw [e,abs_mul,abs_mul,abs_of_pos (q_pos _),abs_of_pos
    (show 0 < 1+(v-slope p j) by linarith [hj.2.2.1])]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (q_pos _).le (by linarith [hj.2.2.1])) (abs_nonneg _)

def sample (v : ℝ) (p j m : ℕ) (a : Fin (number p) × Fin (2^m)) :=
  pointAt v p j (16*a.1.val) (bead m a.2.val)

lemma sample_mem (hp : 3 ≤ p) (hj : apt v p j) {m : ℕ}
    (a : Fin (number p) × Fin (2^m)) :
    sample v p j m a ∈ imageAt v ∩ closedBall (center v p j) (q (6*p)) :=
  packet_mem hp hj _ (bead_C a.2.isLt)

lemma sample_sep (hj : apt v p j) {m : ℕ}
    (a b : Fin (number p) × Fin (2^m)) (hne : a ≠ b) :
    q (7*p)*q m < dist (sample v p j m a) (sample v p j m b) := by
  unfold sample
  by_cases he : a.1 = b.1
  · have hdiff : a.2 ≠ b.2 := fun e => hne (Prod.ext he e)
    rw [he]
    have h := bead_sep a.2.isLt b.2.isLt (Fin.val_ne_of_ne hdiff)
    linarith [within_row hj (16*b.1.val) (bead m a.2.val) (bead m b.2.val),
      mul_le_mul_of_nonneg_left h (q_pos (7*p)).le,mul_pos (q_pos (7*p)) (q_pos m)]
  · exact lt_of_le_of_lt
      ((mul_le_of_le_one_right (q_pos _).le (q_le_one m)).trans (by linarith [q_pos (7*p)]))
      (other_row hj (bead_C a.2.isLt) (bead_C b.2.isLt) (Fin.val_ne_of_ne he))

end SlopeClouds

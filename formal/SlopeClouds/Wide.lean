import SlopeClouds.Separation

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {v t s u : ℝ} {p j i l w : ℕ}

lemma stride_sep (hj : apt v p j) (hw : 0 < w) (hil : i+w ≤ l) :
    2*w*q (7*p) < dist (pointAt v p j (16*i) 0) (pointAt v p j (16*l) 0) := by
  have h₁ := (row_error hj (16*i) C_zero).2
  have h₂ := (row_error hj (16*l) C_zero).1
  push_cast at h₁ h₂
  have hu : (i:ℝ)+w ≤ l := by exact_mod_cast hil
  have h₃ := mul_le_mul_of_nonneg_right hu (q_pos (7*p)).le
  rw [Real.dist_eq]
  apply lt_of_lt_of_le _ (neg_le_abs _)
  apply (mul_lt_mul_iff_left₀ (denom_pos v)).mp
  linarith [q_pos (7*p),
    mul_le_mul_of_nonneg_left (denom_two hj) (show 0 ≤ w*q (7*p)
      from mul_nonneg (Nat.cast_nonneg _) (q_pos _).le),
    mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ w by exact_mod_cast hw) (q_pos (7*p)).le]

lemma stride_index {n w : ℕ} (hn : 0 < n) (hw : 0 < w) (a : Fin ((n-1)/w+1)) :
    a.val*w < n := by
  have h := (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_lt_succ a.isLt)
  omega

lemma stride_count {n w : ℕ} (_hn : 0 < n) (hw : 0 < w) :
    n ≤ ((n-1)/w+1)*w := by
  have h := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self ((n-1)/w))
  rw [Nat.succ_eq_add_one] at h
  omega

lemma packet_stride (hp : 3 ≤ p) (hj : apt v p j) (hu : 0 < u)
    (hw : 0 < w) (hw' : u ≤ w*q (7*p)) :
    (number p:ℝ) ≤ (N (imageAt v ∩ closedBall (center v p j) (q (6*p))) u:ℝ) * w := by
  let g := (number p-1)/w+1
  let f : Fin g → ℝ := fun a => pointAt v p j (16*(a.val*w)) 0
  have hn : 0 < number p := by unfold number; positivity
  have hm : ∀ a, f a ∈ imageAt v ∩ closedBall (center v p j) (q (6*p)) :=
    fun a => packet_mem hp hj ⟨a.val*w,stride_index hn hw a⟩ C_zero
  have hs (a b : Fin g) (hab : a.val < b.val) : 2*u < dist (f a) (f b) := by
    have e : a.val*w+w ≤ b.val*w := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hab
    exact lt_of_le_of_lt (by linarith) (stride_sep hj hw e)
  have he := pack_N hu f hm (by
    intro a b hn
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hn) with hl|hl
    · exact hs a b hl
    · rw [dist_comm]
      exact hs b a hl)
  rw [Fintype.card_fin] at he
  have h₀ : (number p:ℝ) ≤ (g:ℝ)*w := by exact_mod_cast stride_count hn hw
  exact h₀.trans (mul_le_mul_of_nonneg_right he (by positivity))

lemma packet_coarse (hp : 3 ≤ p) (hj : apt v p j) (hu : 0 < u)
    (h : q (7*p) ≤ 2*u) :
    q (6*p)/u ≤ 192*(N (imageAt v ∩ closedBall (center v p j) (q (6*p))) u:ℝ) := by
  let w := ⌊u/q (7*p)⌋₊+1
  have hq := q_pos (7*p)
  have e : u ≤ (w:ℝ)*q (7*p) := by
    unfold w
    rw [Nat.cast_add,Nat.cast_one]
    exact ((div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)).le
  have e' : (w:ℝ)*q (7*p) ≤ 3*u := by
    unfold w
    rw [Nat.cast_add,Nat.cast_one]
    linarith [(le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg hu.le hq.le))]
  let n := N (imageAt v ∩ closedBall (center v p j) (q (6*p))) u
  have h₁ := packet_stride hp hj hu (show 0 < w from Nat.succ_pos _) e
  rw [div_le_iff₀ hu]
  change q (6*p) ≤ 192*(n:ℝ)*u
  rw [←aspect,←number_eq hp]
  change (number p:ℝ) ≤ (n:ℝ)*w at h₁
  linarith [mul_le_mul_of_nonneg_right h₁ hq.le,
    mul_le_mul_of_nonneg_left e' (Nat.cast_nonneg (α:=ℝ) n)]

end SlopeClouds

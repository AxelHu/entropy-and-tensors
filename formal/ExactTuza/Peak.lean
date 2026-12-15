import ExactTuza.Weighted
import ExtremeBalls.Peak

/-! The extra linear summand breaks ties at the peak. For b at least two, descent to the right is strict. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

variable {a b n m L : ℕ}

def total (a b n : ℕ) := n+b+prize a b n

lemma Ready.room (h : Ready a b m L) : b*(b+1) < a := by
  have hb := h.hb
  have hm := h.bm
  nlinarith [h.lo]

lemma Ready.peak_big (h : Ready a b m L) : 2 ≤ peak a b :=
  (peak_room (by have := h.hb; omega) h.ap h.room).1

lemma binom_two (hb : 2 ≤ b) (hn : 2 ≤ n) : 2*(n+1) ≤ (n+b).choose b := by
  rw [← Nat.choose_symm_add]
  refine le_trans ?_ (Nat.choose_le_choose n (Nat.add_le_add_left hb n))
  rw [Nat.choose_symm_add,Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  rw [show n+2-1 = n+1 by omega]
  nlinarith

lemma double_gap (hb : 2 ≤ b) (hn : 2 ≤ n) (hs : n < a) (he : peak a b ≤ n) :
    prize a b (n+1)+2 ≤ prize a b n := by
  have ht := Nat.choose_mul_succ_eq (n+b) b
  rw [show n+b+1 = n+1+b by omega,show n+1+b-b=n+1 by omega] at ht
  have e1 : (n+1) * prize a b n = (n+b).choose b * ((a-n)*(n+1)) := by
    unfold prize; ring
  have e2 : (n+1) * prize a b (n+1) =
      (n+b).choose b * ((a-(n+1))*(n+1+b)) := by
    calc
      _ = (a-(n+1))*((n+1+b).choose b * (n+1)) := by unfold prize; ring
      _ = _ := by rw [← ht]; ring
  have hv := Nat.mul_lt_mul_of_pos_left ((step_lt hs).mpr he) (Nat.succ_pos n)
  rw [e1,e2] at hv
  have hh : (a-(n+1))*(n+1+b)+1 ≤ (a-n)*(n+1) :=
    lt_of_mul_lt_mul_left hv (Nat.zero_le _)
  have h := Nat.mul_le_mul_left ((n+b).choose b) hh
  rw [mul_add,mul_one,← e2,← e1] at h
  apply le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [mul_add,mul_comm _ 2]
  exact (Nat.add_le_add_left (binom_two hb hn) _).trans h

lemma total_lt (h : Ready a b m L) (hn : n ≤ a) (he : n ≠ peak a b) :
    total a b n < total a b (peak a b) := by
  rcases lt_or_gt_of_ne he with hl|hl
  · have hs : prize a b n ≤ prize a b (peak a b) := prize_le hn
    unfold total; omega
  induction n, hl using Nat.le_induction with
  | base =>
    have := double_gap h.hb h.peak_big hn le_rfl
    simp only [total,Nat.succ_eq_add_one]; omega
  | succ n hn' ih =>
    have ht : peak a b ≤ n := by omega
    have hh := double_gap h.hb (h.peak_big.trans ht) hn ht
    have hs := ih (by omega) (by omega)
    unfold total at hs ⊢
    omega

lemma price_zero (hn : n ≤ a) (b : ℕ) : price a b 0 n = (total a b n:ℝ) := by
  rw [price,total,prize,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_add,add_zero]

lemma Ready.max_zero (h : Ready a b m L) : Ceiling a b 0 (total a b (peak a b)) := by
  intro n _ hn
  rw [price_zero hn]
  by_cases he : n=peak a b
  · rw [he]
  exact_mod_cast (total_lt h hn he).le


end ExactTuza

import ExactTuza.Local
import ExactTuza.Rigid

/-! An explicit sufficient asymmetric range, with a separate scale for long rows. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

open Sys

structure Ready (a b m L : ℕ) : Prop where
  hb : 2 ≤ b
  hm : b^2 ≤ m
  lo : 256*b*m ≤ a
  top : a+b ≤ L*m
  big : 4*slackCost b L < m

def threshold (b : ℕ) :=
  (256*b)*max (b^2) (4*slackCost b (1024*b)+1)

variable {a b m L : ℕ}

lemma Ready.bm (h : Ready a b m L) : b ≤ m := by
  have := h.hb
  have := h.hm
  nlinarith

lemma Ready.mp (h : Ready a b m L) : 0 < m := by
  have := h.bm
  have := h.hb
  omega

lemma Ready.lp (h : Ready a b m L) : 0 < L :=
  Nat.pos_of_mul_pos_right ((show 0 < a+b by have := h.hb; omega).trans_le h.top)

lemma Ready.ab (h : Ready a b m L) : 256*b ≤ a :=
  (Nat.le_mul_of_pos_right _ h.mp).trans h.lo

lemma Ready.ap (h : Ready a b m L) : 4 ≤ a := by
  have := h.ab
  have := h.hb
  omega

theorem ready (hb : 2 ≤ b) (ha : threshold b ≤ a) :
    Ready a b (a/(256*b)) (1024*b) := by
  let m := a/(256*b)
  have hn : 0 < 256*b := by omega
  have hh : max (b^2) (4*slackCost b (1024*b)+1) ≤ m :=
    (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm]; exact ha)
  obtain ⟨hm,hg⟩ := max_le_iff.mp hh
  refine ⟨hb,hm,Nat.mul_div_le _ _,?_,hg⟩
  have he : a < (m+1)*(256*b) :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self m)
  have hp : 1 ≤ m := by omega
  change a+b ≤ 1024*b*m
  nlinarith

lemma Ready.loss_large (h : Ready a b m L) : 17^b ≤ lossFactor b L := by
  have ht : 17 ≤ 8*L*(b+1)^3 := by
    have hp := h.lp
    have hb := h.hb
    have hh := Nat.pow_le_pow_left (by omega : 3 ≤ b+1) 3
    nlinarith
  have hb := h.hb
  exact (Nat.pow_le_pow_left ht b).trans
    ((Nat.pow_le_pow_right (by omega) (Nat.le_succ b)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))

lemma Ready.loss_pos (h : Ready a b m L) : 0 < lossFactor b L :=
  (by positivity : 0 < 17^b).trans_le h.loss_large

end ExactTuza

import LocalDecoder.Cost

/-! The cyclic observation and the separated powers charged to an
input. The size of the input itself will be within a constant factor
of the lower bound. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

structure Scale (n m b : ℕ) : Prop where
  start : 0 < n
  few : 2*n ≤ m
  many : 4 ≤ m
  wide : (2*m)^n ≤ b

def row (m : ℕ) (i : Fin n) : ℕ := (2*m)^(n-1-i.val)

namespace Scale
variable (h : Scale n m b)

include h

lemma pos : 0 < m := by have := h.many; omega

lemma base : 0 < b := (pow_pos (by have := h.many; omega) _).trans_le h.wide

lemma row_pos (i : Fin n) : 0 < row m i := by
  unfold row; have := h.pos;positivity

lemma sep {i j : Fin n} (g : i < j) : 2*m*row m j ≤ row m i := by
  unfold row; rw [← pow_succ']
  have : i.val < j.val := g
  exact Nat.pow_le_pow_right (by have := h.many;omega) (by omega)

lemma room (i : Fin n) : (m+1)*row m i ≤ m*b := by
  have s : 2*m*row m i ≤ b := by
    unfold row; rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by have := h.many;omega) (by omega : n-1-i.val+1 ≤ n)).trans h.wide
  have := h.pos
  nlinarith

lemma ambient (i : Fin n) : 4*b ≤ 2*(m*b)-row m i := by
  have e := h.room i
  have y := Nat.mul_le_mul_right b h.many
  rw [add_mul,one_mul] at e
  omega

def code : Code (Fin n) where
  B := 4*b
  A i := row m i - 1
  N i := 2*(m*b)-row m i-(row m i-1)
  period i := by
    have := h.ambient i;omega
  onto := by
    refine ⟨⟨n-1,by have := h.start;omega⟩,?_⟩
    simp [row]

lemma interval (i : Fin n) : row m i ≤ m*b := by
  have := h.room i;nlinarith

lemma span (i : Fin n) :
    h.code.N i + h.code.A i = 2*(m*b)-row m i := by
  simp only [code]; have := h.interval i;omega

lemma order {i j : Fin n} (e : i < j) :
    2*(m*b)-row m i < 2*(m*b)-row m j-m*row m j + row m j := by
  have q := h.sep e
  have a := h.room j
  have b := h.row_pos j
  have r := h.interval i
  rw [add_mul,one_mul] at a
  rw [mul_assoc] at q
  have := Nat.mul_pos h.pos b
  omega

lemma under (i : Fin n) :
    2*(m*b)-row m i-m*row m i + row m i ≤ 2*(m*b)-row m i := by
  have := h.room i;rw [add_mul,one_mul] at this
  have := Nat.le_mul_of_pos_left (row m i) h.pos;omega

def stair : Stair h.code (m*b) where
  test i := 2*(m*b)-row m i-m*row m i
  price i := row m i
  large i := by have := h.room i; rw [add_mul,one_mul] at this;omega
  bounded i := by
    rw [h.span]; have := h.room i; rw [add_mul,one_mul] at this
    have := Nat.le_mul_of_pos_left (row m i) h.pos;omega
  seen i := by simp only [code];have := h.row_pos i;omega
  separate i j g q := by
    rw [h.span]
    rcases g.lt_or_gt with u|u
    · exact False.elim ((h.order u).not_ge (q.trans (h.under i)))
    exact h.order u
  decrease i j q := by
    simp only [code]
    rcases lt_trichotomy i j with u|rfl|u
    · have := h.sep u
      have := Nat.le_mul_of_pos_left (row m j) (show 0 < 2*m by have := h.pos;omega);omega
    · exact le_rfl
    exact False.elim ((h.order u).not_ge (q.trans (h.under j)))

end Scale

end
end ArityCost

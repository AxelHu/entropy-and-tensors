import ArityCost.Space
import ArityCost.Ports

/-! Active and spare readings for one color. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

lemma lift_error {N : ℕ} (u v : Cyc p N) :
    dv p N (((u+v).val:ℤ) - ((u.val:ℤ)+v.val)) := by
  rw [←dv.cast,Int.cast_sub,Int.cast_add,dv.uncast,dv.uncast,dv.uncast,sub_self]

def level (b m : ℕ) (i : Fin n) := 2*(m*b)-row m i

theorem exact_level (i : Fin n) : level b m i = h.stair.test i+m*row m i := by
  simp only [level,stair]
  have := h.room i
  rw [add_mul,one_mul] at this
  omega

def active (i : Fin n) (p : ℕ) [NeZero p] :
    Port p (level b m i) (marked i) h.code.A (h.space p) where
  read := h.primeRow p
  depth x j _ := dvd_mul_right _ _
  error x y j := by
    change dv _ _ ((p:ℤ)^_ * (((x.1 j+y.1 j).val):ℤ) -
      ((p:ℤ)^_ * ((x.1 j).val:ℤ) + (p:ℤ)^_ * ((y.1 j).val:ℤ)))
    rw [←mul_add,←mul_sub]
    apply ((lift_error (x.1 j) (y.1 j)).scale (h.code.A j)).weaken
    rw [add_comm,h.span]
    simp only [marked,mem_Iio,code,level]
    split
    · have := h.interval j
      have := h.row_pos i
      omega
    rename_i g
    rcases (le_of_not_gt g).eq_or_lt with rfl|u
    · exact le_rfl
    have := h.sep u
    have := Nat.le_mul_of_pos_left (row m j) (show 0 < 2*m by have := h.pos;omega)
    omega

def extra (i : Fin n) (j : Rows m n) (p : ℕ) [NeZero p] :
    Port p (level b m i) (marked i) h.code.A (h.space p) where
  read x l := if l = i then ((x.2 i j).val:ℤ) else 0
  depth x l u := by
    have ne : l ≠ i := (mem_Iio.mp u).ne
    rw [if_neg ne]
    exact dv.zero _ _
  error x y l := by
    by_cases e : l = i
    · subst l
      simp only [if_true,Prod.snd_add,Pi.add_apply]
      exact (lift_error _ _).weaken (by unfold level;split <;> omega)
    simp [e,dv]

omit [NeZero p] in
theorem deep (i j : Fin n)
    (P : Port p (level b m i) (marked i) h.code.A (h.space p))
    (hj : j ∈ marked i) (x : h.space p) : dv p (m * row m i) (P.read x j) := by
  have s := h.sep (mem_Iio.mp hj)
  rw [mul_assoc] at s
  have z := Nat.mul_pos h.pos (h.row_pos i)
  exact (P.depth x j hj).weaken (by simp only [code]; omega)

end Scale

end
end ArityCost

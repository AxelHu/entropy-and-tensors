import PolarSigns.Block
import PolarSigns.Squares

/-!
For every finite involutive ring, the linear trace-one condition
is equivalent to a four-copy polarization (in two pairs of copies).
-/
namespace PolarSigns
open Matrix

variable {R : Type*} [Ring R] [StarRing R]

def frame (R : Type*) [Ring R] (x y : ℕ) : Two R := !![x,y;y,-(x:R)]

theorem frame_square (R : Type*) [Ring R] (x y : ℕ) :
    frame R x y ^ 2 = scalar (Fin 2) ((x:R)^2 + (y:R)^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,scalar_apply,pow_two,
    (Nat.cast_commute x (y:R)).eq, add_comm]

omit [StarRing R] in
theorem frame_commute (x y : ℕ) (a : R) :
    Commute (frame R x y) (scalar (Fin 2) a) := by
  change _ * _ = _ * _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,scalar_apply,Matrix.mul_apply,Fin.sum_univ_two,
      (Nat.cast_commute x a).eq,(Nat.cast_commute y a).eq]

theorem frame_star (R : Type*) [Ring R] [StarRing R] (x y : ℕ) :
    star (frame R x y) = frame R x y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame]

theorem four (R : Type*) [Ring R] [StarRing R] [Finite R] :
    (∃ a : R, Balanced a) ↔ ∃ e : Two (Two R), Polar e := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨x,y,n,hn⟩ := nil_squares R
    have h' : Balanced (scalar (Fin 2) a) := by
      unfold Balanced
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [scalar_apply,Matrix.star_eq_conjTranspose,star_eq h]
    refine to_pair _ _ h' (frame_star R x y) (frame_commute x y a) ⟨n,?_⟩
    have he := congrArg (scalar (Fin 2)) hn
    rw [frame_square]
    simpa only [map_pow,map_add,map_one,map_zero] using he
  · rintro ⟨e,h⟩
    exact ⟨_,corner (corner h.1 0) 0⟩

theorem from_copies {n : Type*} [Fintype n] [DecidableEq n] (i : n)
    [Finite R] (h : ∃ e : Matrix n n R, Polar e) :
    ∃ e : Two (Two R), Polar e := by
  obtain ⟨_,hp⟩ := h
  exact (four R).mp ⟨_,corner hp.1 i⟩

end PolarSigns

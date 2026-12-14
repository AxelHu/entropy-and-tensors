import PolarSigns.Cubic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! A universal two-by-two construction for polarizations. -/
namespace PolarSigns

open Matrix
abbrev Two (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R : Type*} [Ring R] [StarRing R]

def pair (a u : R) : Two R := !![a, a*u; -star (a*u), star a]

theorem corner {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n R}
    (h : Balanced P) (i : n) : Balanced (P i i) := by
  have e := congrArg (fun x : Matrix n n R => x i i) h
  simpa [Balanced, Matrix.star_eq_conjTranspose] using e

theorem balanced_pair (a u : R) (h : Balanced a) : Balanced (pair a u) := by
  unfold Balanced
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair,Matrix.star_eq_conjTranspose,star_eq h]

theorem defect_pair (a u : R) (h : Balanced a) (hu : star u = u) (hc : Commute u a) :
    defect (pair a u) = scalar (Fin 2) (defect a * (1 + u^2)) := by
  have ea : star a = 1-a := star_eq h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [defect,pair,scalar_apply,hu,ea] <;>
    simp only [pow_two,mul_sub,sub_mul,mul_one,one_mul,mul_add,mul_assoc,
      hc.eq,hc.left_comm] <;> noncomm_ring

theorem to_pair (a u : R) (h : Balanced a) (hu : star u = u) (hc : Commute u a)
    (hn : IsNilpotent (1 + u^2)) : ∃ e : Two R, Polar e := by
  have hd : IsNilpotent (defect (pair a u)) := by
    obtain ⟨n,hn⟩ := hn
    have hu' := ((Commute.one_left a).add_left (hc.pow_left 2)).symm
    have hk : Commute (defect a) (1 + u^2) := (hu'.mul_left hu').sub_left hu'
    refine ⟨n,?_⟩
    rw [defect_pair a u h hu hc,← map_pow,hk.mul_pow,hn,mul_zero,map_zero]
  obtain ⟨_,e⟩ := polish _ (balanced_pair a u h) hd
  exact ⟨_,e⟩

theorem dyadic (h : IsNilpotent (2 : R)) :
    (∃ a : R, Balanced a) ↔ ∃ e : Two R, Polar e := by
  constructor
  · rintro ⟨a,ha⟩
    exact to_pair a 1 ha (star_one R) (Commute.one_left a) (by simpa [one_add_one_eq_two])
  · rintro ⟨e,he⟩
    exact ⟨_,corner he.1 0⟩

end PolarSigns

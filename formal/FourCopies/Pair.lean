import FourCopies.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Two-by-two matrix notation and mixed-sign pairs. -/
namespace FourCopies
abbrev Two (R : Type*) := Matrix (Fin 2) (Fin 2) R
variable {R : Type*} [Ring R] [StarRing R]

def join (x y : R) : Two R := !![x,0;0,y]
def twin (x : R) := join x x
def plane (a b : R) : Two R := !![a,1;1,b]

theorem Similar.both {a b c d : R} (h : Similar a b) (g : Similar c d) :
    Similar (join a c) (join b d) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  refine ⟨join u v,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [join,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two]

omit [StarRing R] in
theorem joined_units {x y : R} (a : IsUnit x) (b : IsUnit y) :
    IsUnit (join x y) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  refine ⟨⟨join u v,join (↑u⁻¹:R) ↑v⁻¹,?_,?_⟩,rfl⟩ <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [join]

omit [StarRing R] in
theorem twin_one : twin (1:R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [join,twin]

theorem change_bottom {a b : R} (m : Match b a) :
    Similar (plane 0 a) (plane 0 b) := by
  obtain ⟨t,rfl⟩ := m
  refine ⟨!![1,t;0,1],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plane,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two,tr]
  abel

theorem split_mixed {e b : R} (se : Symm e) (eb : e*b=1) :
    Similar (join e (-e)) (plane 0 e) := by
  have sb : star b = b := by
    unfold Symm at se
    have h := congrArg star eb
    rw [star_one,star_mul,se] at h
    rw [← mul_one (star b),← eb,← mul_assoc,h,one_mul]
  have be : b*e=1 := by
    have h := congrArg star eb
    rwa [star_one,star_mul,sb,show star e=e from se] at h
  refine ⟨!![b,1;b,0],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [join,plane,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two,sb,eb,be]

theorem mixed [Finite R] {e : R} (se : Symm e) (ue : IsUnit e)
    (m : Match e 1) :
    Similar (join (1:R) (-1)) (join e (-e)) := by
  obtain ⟨b,hb⟩ := ue.exists_right_inv
  have un : IsUnit (plane 0 e) := by
    apply IsUnit.of_mul_eq_one !![-e,1;1,0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [plane]
  exact (split_mixed (show Symm (1:R) from star_one _) (mul_one 1)).trans
    ((change_bottom m).trans ((split_mixed se hb).reverse un))

end FourCopies

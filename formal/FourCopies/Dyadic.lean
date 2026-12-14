import FourCopies.Shear
import FourCopies.Even

/-!
Four copies over the 2-primary part, given a unit realizing the
one-copy congruence modulo the nilpotent filtration.
-/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

abbrev Four (R : Type*) := Two (Two R)
def basis (R : Type*) [Ring R] : Four R :=
  !![!![1,0;1,0], !![1,1;-1,0]; !![1,0;1,1], !![0,-1;0,0]]

set_option maxHeartbeats 600000 in
theorem basis_split (e : R) :
    star (basis R)*twin (twin e)*basis R = join (exceptional e) (even e) := by
  ext i j k t
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t <;>
    simp [basis,join,twin,exceptional,even,Matrix.star_eq_conjTranspose,
      Matrix.mul_apply,Fin.sum_univ_two] <;> noncomm_ring

omit [StarRing R] in
theorem exceptional_unit [Finite R] (h : IsNilpotent (2:R)) :
    IsUnit (exceptional (1:R)) := by
  obtain ⟨b,hb⟩ := (unit_three h).exists_right_inv
  apply IsUnit.of_mul_eq_one !![b,-b;-b,4*b]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exceptional,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | exact (show 4*b + -b = 3*b by noncomm_ring).trans hb
          | exact (show -b + 4*b = 3*b by noncomm_ring).trans hb

theorem undo_basis [Finite R] (h : IsNilpotent (2:R)) (e : R) :
    Similar (join (exceptional e) (even e)) (twin (twin e)) := by
  have v := joined_units (exceptional_unit h) (even_unit h)
  rw [← basis_split (1:R)] at v
  obtain ⟨b,hb⟩ := (isUnit_of_mul_isUnit_right v).exists_right_inv
  refine ⟨b,?_⟩
  rw [← basis_split,← mul_assoc,← mul_assoc,← star_mul,hb,star_one,one_mul,
      mul_assoc,hb,mul_one]

theorem four_dyadic [Finite R] (l : Levels R) (h : IsNilpotent (2:R))
    {e u : R} (se : Symm e) (ue : IsUnit e) (m : Match e 1) (hu : IsUnit u)
    (r : l.mem 1 (e-star u*u)) :
    Similar 1 (twin (twin e)) := by
  have s : Similar (twin (twin (1:R))) (join (exceptional (1:R)) (even 1)) :=
    ⟨basis R,basis_split 1⟩
  rw [twin_one,twin_one] at s
  exact s.trans (((shear h se ue m).both (even_lift l h se hu r)).trans (undo_basis h e))

end FourCopies

import FourCopies.Corners
import FourCopies.Pair

/-! Exact congruence of the exceptional two-dimensional block. -/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

def exceptional (e : R) : Two R := !![4*e,e;e,e]

theorem lower_shear (t : R) :
    Similar (exceptional (1:R)) (plane 4 (1-3*tr t+12*star t*t)) := by
  refine ⟨!![1,t;0,1-4*t],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exceptional,plane,tr,Matrix.star_eq_conjTranspose,Matrix.mul_apply,
      Fin.sum_univ_two]
  noncomm_ring

theorem upper_shear (s : R) {e : R} (se : Symm e) :
    Similar (plane 4 e) (plane (4+tr ((1-4*e)*s) - star s * e * ((1-4*e)*s)) e) := by
  unfold Symm at se
  refine ⟨!![1-e*s,0;s,1],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plane,tr,Matrix.star_eq_conjTranspose,Matrix.mul_apply,
      Fin.sum_univ_two,se]
  noncomm_ring
  norm_num [nsmul_eq_mul]
  abel

theorem rescale {e b : R} (se : Symm e) (eb : e*b=1) :
    Similar (plane (4*b) e) (exceptional e) := by
  unfold Symm at se
  refine ⟨join e 1,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plane,exceptional,join,Matrix.star_eq_conjTranspose,Matrix.mul_apply,
      Fin.sum_univ_two,se]
  rw [← mul_assoc e 4, (Commute.ofNat_right e 4).eq,mul_assoc 4,eb,mul_one]

theorem shear [Finite R] (h : IsNilpotent (2:R)) {e : R}
    (se : Symm e) (ue : IsUnit e) (m : Match e 1) :
    Similar (exceptional (1:R)) (exceptional e) := by
  obtain ⟨b,l⟩ := ue.exists_left_inv
  obtain ⟨t,ht⟩ := lower_value h m
  obtain ⟨s,hs⟩ := top_shift h se m l
  have u := lower_shear t
  have v := upper_shear s se
  rw [ht] at u
  rw [hs] at v
  exact u.trans (v.trans (rescale se (mul_eq_one_comm.mp l)))

end FourCopies

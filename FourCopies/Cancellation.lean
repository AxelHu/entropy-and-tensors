import FourCopies.Pair
import FourCopies.Dominance

/-! Cancellation of a norm-dominated summand, directly for congruence. -/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

def col (v : R × R) : Two R := !![v.1,0;v.2,0]
def act (m : Two R) (v : R × R) : R × R :=
  ((m * col v) 0 0, (m * col v) 1 0)

omit [StarRing R] in
theorem col_act (m : Two R) (v : R × R) : col (act m v) = m * col v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [act,col,Matrix.mul_apply,Fin.sum_univ_two]

omit [StarRing R] in
theorem act_inv {m n : Two R} (mn : m*n=1) (v : R × R) :
    act m (act n v) = v := by
  unfold act
  change ((m * col (act n v)) 0 0,(m * col (act n v)) 1 0) = v
  rw [col_act,← mul_assoc,mn,one_mul]
  simp [col]

theorem first_entry (v : R × R) (a b : R) :
    (star (col v)*join a b*col v) 0 0 = weight a v.1 + weight b v.2 := by
  simp [join,col,weight,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two]

theorem cancel_dominated [Finite R] {a b d : R} (sa : Symm a) (sb : Symm b)
    (sd : Symm d) (ub : IsUnit b) (ud : IsUnit d) (p : Reach d a) (q : Reach d b)
    (h : Similar (join d a) (join d b)) :
    Similar a b := by
  obtain ⟨m,hm⟩ := h
  have u := joined_units ud ub
  rw [← hm] at u
  obtain ⟨n,hn⟩ := (isUnit_of_mul_isUnit_right u).exists_left_inv
  let e : R × R ≃ R × R := ⟨act m,act n,act_inv hn,act_inv (mul_eq_one_comm.mp hn)⟩
  refine ring_cancel sa sb sd ud p q e ?_
  intro v
  rw [← first_entry,← first_entry,← hm]
  change _ = (star (col (act m v))*join d a*col (act m v)) 0 0
  rw [col_act,star_mul]
  simp only [mul_assoc]

end FourCopies

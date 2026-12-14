import FourCopies.Lift
import FourCopies.Pair
import FourCopies.Corners

/-! Lifting the even plane from a congruence in the residue ring. -/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

def Levels.blocks (l : Levels R) : Levels (Two R) where
  mem k a := ∀ i j, l.mem k (a i j)
  all _ _ _ := l.all _
  stop := by
    obtain ⟨k,hk⟩ := l.stop
    exact ⟨k, by intro a ha; ext i j; exact hk _ (ha i j)⟩
  add ha hb i j := l.add (ha i j) (hb i j)
  mul ha hb i j := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact l.add (l.mul (ha i 0) (hb 0 j)) (l.mul (ha i 1) (hb 1 j))
  inv ha i j := l.inv (ha j i)

def even (e : R) : Two R := !![2*e,e;e,2*e]
def half (e : R) : Two R := !![e,e;0,e]

theorem half_trace {e : R} (se : Symm e) : tr (half e) = even e := by
  unfold Symm at se
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tr,half,even,Matrix.star_eq_conjTranspose,se,two_mul]

omit [StarRing R] in
theorem even_unit [Finite R] (h : IsNilpotent (2:R)) :
    IsUnit (even (1:R)) := by
  obtain ⟨b,hb⟩ := (unit_three h).exists_right_inv
  apply IsUnit.of_mul_eq_one !![2*b,-b;-b,2*b]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [even,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | exact (show 2*(2*b)+ -b = 3*b by noncomm_ring).trans hb
          | exact (show -b + 2*(2*b) = 3*b by noncomm_ring).trans hb

theorem even_lift [Finite R] (l : Levels R) (h : IsNilpotent (2:R))
    {e u : R} (se : Symm e) (hu : IsUnit u) (r : l.mem 1 (e-star u*u)) :
    Similar (even (1:R)) (even e) := by
  let a := e-star u*u
  have sa : Symm a := by unfold a Symm; simp [show star e=e from se]
  have m : l.blocks.mem 1 (half a) := by
    have z : l.mem 1 0 := by simpa using l.left 0 r
    change ∀ i j, l.mem 1 (half a i j)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [half,a,r,z]
  have s := half_trace (show Symm (1:R) from star_one _)
  have v : IsUnit (tr (half (1:R))) := by rw [s]; exact even_unit h
  have t := lift_trace l.blocks _ _ (twin u) m v (joined_units hu hu)
  rw [s,half_trace sa] at t
  have eq : star (twin u) * even 1 * twin u + even a = even e := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [even,join,twin,a,Matrix.star_eq_conjTranspose,Matrix.mul_apply,
        Fin.sum_univ_two] <;> noncomm_ring
  rwa [eq] at t

end FourCopies

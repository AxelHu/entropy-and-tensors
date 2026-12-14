import FourCopies.Eisenstein
import FourCopies.Even

/-! Twisting the binary even plane by *any* symmetric unit. -/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

theorem eisen_norm {x : R} (s : Symm x) :
    Similar (even (1:R)) (even (1+x+x*x)) := by
  unfold Symm at s
  refine ⟨!![x,-1;1,x+1],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [even,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two,s] <;>
      noncomm_ring <;> norm_num [nsmul_eq_mul,zsmul_eq_mul] <;> rw [← one_add_one_eq_two] <;> abel

theorem scale_even {a x : R} :
    Similar (even a) (even (star x*a*x)) := by
  refine ⟨twin x,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twin,join,even,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two] <;>
      noncomm_ring

theorem even_congruence [Finite R] (h : IsNilpotent (2:R)) {e : R} (se : Symm e)
    (ue : IsUnit e) : Similar (even (1:R)) (even e) := by
  obtain ⟨m,y,sy,q⟩ := norm_power h se ue
  have g := eisen_norm sy
  rw [q] at g
  obtain ⟨x,hx⟩ := (ue.pow m).exists_right_inv
  have sx : Symm (e^m) := by rw [Symm,star_pow,show star e=e from se]
  have xx : star x * e^m = 1 := by
    have p := congrArg star hx
    rwa [star_mul,star_one,show star (e^m)=e^m from sx] at p
  have c := g.trans (scale_even (x:=x))
  rw [two_mul,add_assoc,add_comm m 1,pow_add,pow_add,pow_one,← mul_assoc,xx,one_mul,
    mul_assoc,hx,mul_one] at c
  exact c

end FourCopies

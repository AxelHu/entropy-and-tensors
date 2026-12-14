import FourCopies.Pair
import FourCopies.Corners

/-! The odd component given the scalar sum of two squares identity. -/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

theorem half_match (h : IsUnit (2:R)) {e : R} (se : Symm e) :
    Match e 1 := by
  obtain ⟨u,hu⟩ := h.exists_right_inv
  refine ⟨u*(e-1), h.mul_right_inj.mp ?_⟩
  have st := congrArg star hu
  simp only [star_mul,star_one,star_ofNat] at st
  have m : (2:R)*star (u*(e-1)) = e-1 := by
    rw [star_mul,(Commute.ofNat_left 2 _).eq,mul_assoc,st,mul_one,star_sub,
        show star e=e from se,star_one]
  rw [tr,mul_add,mul_one,mul_add,← mul_assoc,hu,one_mul,m]
  rw [two_mul,← one_add_one_eq_two]
  abel

theorem minus_plane {e : R} (x y : ℕ) (q : (x:R)^2+(y:R)^2 = -1) :
    Similar (twin e) (-twin e) := by
  refine ⟨!![(x:R),(y:R);(y:R),-(x:R)],?_⟩
  ext i j
  have w := congrArg (fun t : R => e*t) q
  simp only [pow_two,mul_neg,mul_one,mul_add] at w
  fin_cases i <;> fin_cases j <;>
    simp [twin,join,Matrix.star_eq_conjTranspose,Matrix.mul_apply,
      Fin.sum_univ_two,(Nat.cast_commute x e).eq,(Nat.cast_commute y e).eq,mul_assoc,
      (Nat.cast_commute x (y:R)).eq] <;> first | exact w | exact (add_comm _ _).trans w

theorem doubled_match {e : R} (m : Match e 1) : Match (twin e) 1 := by
  obtain ⟨t,rfl⟩ := m
  refine ⟨twin t,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tr,twin,join,Matrix.star_eq_conjTranspose]

theorem four_odd [Finite R] (h : IsUnit (2:R)) (x y : ℕ)
    (q : (x:R)^2+(y:R)^2 = -1) {e : R} (se : Symm e) (ue : IsUnit e) :
    Similar 1 (twin (twin e)) := by
  have ste : Symm (twin e) := by
    unfold Symm at *
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twin,join,se]
  have u := joined_units ue ue
  have m := mixed ste u (doubled_match (half_match h se))
  have id (z : Two R) : Similar z z := ⟨1,by simp⟩
  have b := minus_plane (e:=(1:R)) x y q
  rw [twin_one] at b
  have a := (id 1).both b
  have p := twin_one (R:=Two R)
  unfold twin at p
  rw [p] at a
  have g := (minus_plane (e:=e) x y q).reverse u.neg
  exact a.trans (m.trans ((id _).both g))

end FourCopies

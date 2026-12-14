import FourCopies.Power
import FourCopies.Plane
import FourCopies.OddOrder
import FourCopies.Primary

/-!
The unconditional four-copy theorem for every finite ring with involution,
without classification, semisimplicity, or restrictions on characteristic.
-/
namespace FourCopies

variable {R : Type*} [Ring R] [StarRing R] [Finite R]

theorem dyadic_case (h : IsNilpotent (2:R)) {e : R} (se : Symm e) (ue : IsUnit e)
    (p : Similar (ac 1) (ac e)) :
    Similar 1 (twin (twin e)) := by
  obtain ⟨a,sa,ua,ma,z⟩ := normalized se ue ((pair_test se ue).mp p)
  have s : Similar (twin (twin (1:R))) (join (exceptional (1:R)) (even 1)) :=
    ⟨basis R,basis_split 1⟩
  rw [twin_one,twin_one] at s
  have q := (shear h sa ua ma).both (even_congruence h sa ua)
  exact s.trans (q.trans ((undo_basis h a).trans ((z.both z).both (z.both z))))

theorem positive_four {e : R} (se : Symm e) (ue : IsUnit e)
    (p : Similar (ac 1) (ac e)) :
    Similar 1 (twin (twin e)) := by
  obtain ⟨k,m,r⟩ := dyadic_factor (Nat.card_pos (α:=R))
  have h : (((2*m+1:ℕ):R))*((2^k:ℕ):R) = 0 := by
    rw [← Nat.cast_mul,← r,← nsmul_one,card_nsmul_eq_zero']
  have c := complementary R (2*m+1) (2^k) h
      (Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr ⟨m,rfl⟩))
  refine c.four (prj_star _ _) (prj_star _ _) ?_ ?_
  · have z := factor_zero R (2*m+1) (2^k) h
    rw [Nat.cast_pow,Nat.cast_ofNat] at z
    have j := (prj_star R (2*m+1)).ac p
    rw [map_one] at j
    refine dyadic_case ⟨k,z⟩ ?_ (ue.map _) j
    rw [Symm,← prj_star,show star e=e from se]
  · have z := factor_zero R (2^k) (2*m+1)
      ((Nat.cast_commute (2^k) _).eq.trans h)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,add_eq_zero_iff_eq_neg] at z
    have unit : IsUnit (2:Part R (2^k)) := IsUnit.of_mul_eq_one (-m) (by
      rw [mul_neg,z,neg_neg])
    obtain ⟨x,y,q⟩ := odd_squares unit
    refine four_odd unit x y q ?_ (ue.map _)
    rw [Symm,← prj_star,show star e=e from se]

theorem four_criterion {e : R} (se : Symm e) (ue : IsUnit e)
    {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    (w : Similar 1 (Matrix.scalar I e)) :
    Similar 1 (twin (twin e)) :=
  positive_four se ue (from_power se ue i w)

end FourCopies

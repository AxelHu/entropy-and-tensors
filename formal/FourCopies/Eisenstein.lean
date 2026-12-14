import FourCopies.Trace

/-!
Norm from the unramified binary quadratic plane. No commutativity
of the ambient ring, no residue assumption. All square-root
iterations take place in the single element subalgebra.
-/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

theorem dyadic_factor {n : ℕ} (positive : 0 < n) :
    ∃ k m : ℕ, n=(2*m+1)*2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨a,rfl⟩|⟨a,rfl⟩
    · obtain ⟨k,m,e⟩ := ih a (by omega) (by omega)
      exact ⟨k+1,m,by rw [pow_succ,← mul_assoc,← e,mul_two]⟩
    · exact ⟨0,a,by simp⟩

omit [StarRing R] in
theorem dyadic_nil (h : IsNilpotent (2:R)) {a : R} {k : ℕ} (q : a^(2^k) = 1) :
    IsNilpotent (a-1) := by
  induction k generalizing a with
  | zero => simp only [pow_zero,pow_one] at q; rw [q,sub_self]; exact ⟨1,by simp⟩
  | succ k ih =>
    rw [pow_succ',pow_mul] at q
    have m := ih q
    have n := (Commute.ofNat_left 2 (a-1)).isNilpotent_mul_right h
    have c : Commute (a^2-1) (2*(a-1)) :=
      (Commute.ofNat_right _ 2).mul_right
        ((((Commute.refl a).pow_left 2).sub_left (Commute.one_left a)).sub_right
          (Commute.one_right _))
    apply IsNilpotent.of_pow (m:=2)
    rw [show (a-1)^2 = (a^2-1) - 2*(a-1) by noncomm_ring]
    exact c.isNilpotent_sub m n

theorem solve_norm {a : R} (ha : IsNilpotent a) (sa : Symm a) :
    ∃ y, Symm y ∧ y + y*y = a := by
  have it (k : ℕ) :
      ∃ y : R, Symm y ∧ Commute a y ∧ (∃ t, y = t*a) ∧
          ∃ z, a-y-y*y = z*a^k := by
    induction k with
    | zero => exact ⟨0,by simp [Symm],Commute.zero_right _,⟨0,by simp⟩,a,by simp⟩
    | succ k ih =>
      obtain ⟨y,sy,cy,⟨t,ht⟩,z,hz⟩ := ih
      let w := a-y*y
      have hw : w = (1-y*t)*a := by
        unfold w
        rw [sub_mul,one_mul,mul_assoc,← ht]
      have cw : Commute a w := (Commute.refl _).sub_right (cy.mul_right cy)
      have c : Commute w y := cy.sub_left ((Commute.refl _).mul_left (Commute.refl _))
      have sw : Symm w := by simp [w,Symm,show star y=y from sy,show star a=a from sa]
      refine ⟨w,sw,cw,⟨_,hw⟩,-z*(t+(1-y*t)),?_⟩
      have eq : a-w-w*w = -(a-y-y*y)*(y+w) := by
        calc
          _ = y*y-w*w := by unfold w; noncomm_ring
          _ = (y-w)*(y+w) := by rw [mul_add (y-w),sub_mul y w,sub_mul y w,c.eq]; abel
          _ = _ := by unfold w; noncomm_ring
      have f : y+w = (t+(1-y*t))*a := by rw [add_mul,← hw,← ht]
      rw [eq,hz,← neg_mul,mul_assoc,((cy.add_right cw).pow_left k).eq,f,pow_succ']
      simp only [mul_assoc]
  obtain ⟨n,hn⟩ := ha
  obtain ⟨y,sy,_,_,z,hz⟩ := it n
  rw [hn,mul_zero] at hz
  exact ⟨y,sy,by rw [← sub_eq_zero,show y+y*y-a = -(a-y-y*y) by abel,hz,neg_zero]⟩

theorem norm_power [Finite R] (h : IsNilpotent (2:R)) {e : R} (se : Symm e)
    (ue : IsUnit e) :
    ∃ m : ℕ, ∃ y : R, Symm y ∧ 1+y+y*y = e^(2*m+1) := by
  obtain ⟨u,rfl⟩ := ue
  letI : Finite Rˣ := Finite.of_injective (Units.val : Rˣ → R) Units.val_injective
  have ord : (u : R)^orderOf u = 1 := by
    rw [← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]
  obtain ⟨k,m,q⟩ := dyadic_factor (orderOf_pos u)
  rw [q,pow_mul] at ord
  have s : Symm ((u:R)^(2*m+1)-1) := by
    rw [Symm,star_sub,star_pow,show star (u:R) = u from se,star_one]
  obtain ⟨y,sy,hy⟩ := solve_norm (dyadic_nil h ord) s
  exact ⟨m,y,sy,by rw [add_assoc,hy]; abel⟩

end FourCopies

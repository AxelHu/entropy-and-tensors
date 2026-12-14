import DyadicLift.Corner

/-! Separation of the first lift into a fixed corner test and a
quadratic refinement test on the complementary corner. -/
namespace DyadicLift.Seed
variable {R : Type*} [Ring R] [StarRing R]
variable {K : Seed R} {n : ℕ} {e f x a : R}

omit [StarRing R] in
lemma Idem.complement (ee : e*e=e) : (1-e)*(1-e)=1-e := by
  rw [sub_mul,one_mul,mul_sub,mul_one,ee,sub_self,sub_zero]

lemma pull (se : star e=e) (h : K.SymAt n x) : K.SymAt n (e*x*e) := by
  simpa only [se] using h.sand0 e

lemma assemble (se : star e=e) (sa : star a=a) (h : K.At n a)
    (u : K.SymAt n (e*a*e)) (v : K.SymAt n ((1-e)*a*(1-e))) :
    K.SymAt n a := by
  have t := (u.add v).add (((h.lmul (1-e)).rmul e).symm)
  rw [show e*a*e+(1-e)*a*(1-e)+tr ((1-e)*a*e)=a by
      simp only [tr,star_mul,star_sub,star_one,se,sa]; noncomm_ring] at t
  exact t

lemma project (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (sf : star f=f) (hx : K.At 1 x) :
    K.SymAt 2 (f*(a+inc x)*f -
      (f*a*f+tr (f*x*f)+star (e*x*f)*(e*x*f))) := by
  have step := tf.sand (hx.rmul f)
  rw [show f*(a+inc x)*f-(f*a*f+tr (f*x*f)+star (e*x*f)*(e*x*f)) =
      star (x*f)*(1-e)*(x*f) by
    have d : star (e*x*f)*(e*x*f) = star (x*f)*e*(x*f) := by
      rw [mul_assoc e x f,star_mul,se,mul_assoc,← mul_assoc e e,ee,mul_assoc]
    rw [d]
    simp only [inc,tr,star_mul,sf];noncomm_ring]
  exact step

lemma fixed_test (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (hx : K.At 1 x) :
    K.SymAt 2 (e*(a+inc x)*e) ↔ K.SymAt 2 (e*a*e + inc (e*x*e)) := by
  have h := project (a:=a) se ee tf se hx
  rw [add_assoc (e*a*e)] at h
  exact transport h

lemma free_test (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (hx : K.At 1 x) :
    K.SymAt 1 ((1-e)*(a+inc x)*(1-e)) ↔
    K.SymAt 1 ((1-e)*a*(1-e)+star (e*x*(1-e))*(e*x*(1-e))) := by
  have sf : star (1-e)=1-e := by rw [star_sub,star_one,se]
  have h := (project (a:=a) se ee tf sf hx).shrink (m:=1) (by omega)
  apply transport
  have p := h.add (((hx.lmul (1-e)).rmul (1-e)).symm)
  rw [show ∀ z b c d : R, z-(b+c+d)+c=z-(b+d) from by intros;abel] at p
  exact p

lemma improve (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (ha : K.At 1 a) (sa : star a=a) (hx : K.At 1 x)
    (u : K.SymAt 2 (e*(a+inc x)*e))
    (v : K.SymAt 1 ((1-e)*(a+inc x)*(1-e))) :
    ∃ z, K.At 1 z ∧ K.SymAt 2 (a+inc z) := by
  have t : K.At 1 (a+inc x) := ha.plus ((hx.plus hx.starred).plus (hx.lmul _))
  have s : star (a+inc x)=a+inc x := by simp [inc,star_add,star_mul,tr_star,sa]
  have d := assemble se s t (u.shrink (by omega)) v
  obtain ⟨w,m,f,g⟩ := offdiag se ee d
  have j := tf.sand m
  rw [mul_assoc,f] at j
  refine ⟨x+w,hx.plus m,?_⟩
  rw [← g] at u
  have l := (u.add j).add (increment_add hx m le_rfl)
  rw [show inc w=tr w+star w*w by rfl,show ∀ z b c d r : R, z+b+c+d+(r-(b+(c+d)))=z+r from by intros;abel] at l
  exact l

theorem split (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (ha : K.At 1 a) (sa : star a=a) :
    (∃ x, K.At 1 x ∧ K.SymAt 2 (a+inc x)) ↔
      (∃ u, K.At 1 u ∧ K.SymAt 2 (e*a*e+inc (e*u*e))) ∧
      (∃ v, K.At 1 v ∧ K.SymAt 1 ((1-e)*a*(1-e)+star (e*v*(1-e))*(e*v*(1-e)))) := by
  constructor
  · rintro ⟨x,hx,t⟩
    have sf : star (1-e)=1-e := by rw [star_sub,star_one,se]
    exact ⟨⟨x,hx,(fixed_test se ee tf hx).mp (pull se t)⟩,
      ⟨x,hx,(free_test se ee tf hx).mp ((pull sf t).shrink (by omega))⟩⟩
  · rintro ⟨⟨u,hu,ku⟩,⟨v,hv,kv⟩⟩
    have w := (hu.rmul e).plus (hv.rmul (1-e))
    refine improve se ee tf ha sa w ((fixed_test se ee tf w).mpr ?_)
      ((free_test se ee tf w).mpr ?_)
    · rw [show e*(u*e+v*(1-e))*e=e*u*e by
        rw [mul_assoc,add_mul,mul_assoc u e,ee,mul_assoc v (1-e),sub_mul,one_mul,ee,
          sub_self,mul_zero,add_zero,mul_assoc]]
      exact ku
    · rw [show e*(u*e+v*(1-e))*(1-e)=e*v*(1-e) by
        rw [mul_assoc,add_mul,mul_assoc u e,mul_sub e,mul_one,ee,sub_self,
          mul_zero,zero_add,mul_assoc v (1-e),Idem.complement ee,mul_assoc]]
      exact kv

end DyadicLift.Seed

import DyadicLift.Linear

/-! Compression to the distinguished corner, including the exact
correction when the compressed second defect is zero. -/
namespace DyadicLift.Seed
variable {R : Type*} [Ring R] [StarRing R]
variable {K : Seed R} {n m : ℕ} {D y x z e g : R}

lemma compress_add (se : star e=e) (a : K.SymAt 2 (err D y))
    (b : K.At 1 (g*e-e)) :
    K.SymAt 3 (e*err D (y*g)*e - (e*err D y*e+e*err 1 g*e)) := by
  have eq : e*err D (y*g)*e - (e*err D y*e+e*err 1 g*e) =
      tr (e*err D y*(g*e-e))+star (g*e-e)*err D y*(g*e-e) := by
    rw [cocycle,tr]
    simp only [star_mul,star_sub,se,a.starred]
    noncomm_ring
  rw [eq]
  exact (((a.atDepth.lmul e).mul b).symm).add ((a.sand b).shrink (by omega))

lemma compose (a : K.SymAt n (err D y)) (b : K.SymAt n (err 1 g)) :
    K.SymAt n (err D (y*g)) := by
  rw [cocycle]
  exact (a.sand0 g).add b

lemma offdiag (se : star e=e) (ee : e*e=e) (a : K.SymAt n z) :
    ∃ x, K.At n x ∧ (1-e)*x=x ∧ z+tr x=e*z*e := by
  obtain ⟨v,b,rfl⟩ := a
  refine ⟨-((1-e)*(v+star v*e)),((b.plus (b.starred.rmul e)).lmul _).neg,?_,?_⟩
  · rw [mul_neg,← mul_assoc,show (1-e)*(1-e)=1-e by
      rw [sub_mul,one_mul,mul_sub,mul_one,ee,sub_self,sub_zero]]
  · simp only [tr,star_neg,star_sub,star_one,star_mul,star_add,star_star,se]
    noncomm_ring

theorem aim (refined : K.Refined) (endAt : K.Ends m)
    (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    {b : R} (a : K.SymAt 2 (err D y)) (target : K.SymAt 2 b)
    (c : K.SymAt 3 (e*(err D y-b)*e)) :
    ∃ x, K.At 2 x ∧ err D (y*(1+x))=b := by
  obtain ⟨x,hx,fx,tx⟩ := offdiag se ee (a.sub target)
  have p := (tf.sand hx).shrink (m:=3) (by omega)
  rw [mul_assoc,fx] at p
  have v : K.SymAt 3 (err D y+inc x-b) := by
    rw [inc,show ∀ t u z : R, t+(u+z)-b=t-b+u+z from by intros;abel,tx]
    exact c.add p
  have t := (err_linear hx (by omega) (a.shrink (by omega))
      (a.atDepth.shrink (by omega))).add v
  rw [show ∀ u w : R, u-w+(w-b)=u-b from by intros;abel] at t
  obtain ⟨z,hz,w⟩ := move refined endAt (by omega) target t
  obtain ⟨u,f,l⟩ := combine hx hz (by omega)
  exact ⟨_,f,by rw [← l,← mul_assoc];exact w⟩

theorem repair (refined : K.Refined) (endAt : K.Ends m)
    (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (a : K.SymAt 2 (err D y)) (b : K.SymAt 3 (e*err D y*e)) :
    ∃ x, K.At 2 x ∧ err D (y*(1+x))=0 :=
  aim refined endAt se ee tf a (K.symZero _) (by rwa [sub_zero])

theorem second_test (refined : K.Refined) (endAt : K.Ends m)
    (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (a : K.SymAt 2 (err D y)) :
    (∃ x, K.At 1 x ∧ err D (y*(1+x))=0) ↔
    ∃ g, K.At 1 g ∧ K.SymAt 2 (err 1 (1+g)) ∧
      K.SymAt 3 (e*err D y*e+e*err 1 (1+g)*e) := by
  have c (g : R) (hg : K.At 1 g) :=
    compress_add se a (g:=1+g) (by rw [add_mul,one_mul,add_sub_cancel_left]; exact hg.rmul _)
  constructor
  · rintro ⟨g,hg,h⟩
    have v : K.SymAt 2 (err 1 (1+g)) := by
      rw [cocycle,add_eq_zero_iff_eq_neg] at h
      rw [← neg_eq_iff_eq_neg.mpr h]
      exact (a.sand0 _).neg
    refine ⟨g,hg,v,(transport (c _ hg)).mp ?_⟩
    rw [h,mul_zero,zero_mul]
    exact symZero _ _
  · rintro ⟨g,hg,h,b⟩
    obtain ⟨x,hx,t⟩ := repair refined endAt se ee tf (compose a h)
      ((transport (c _ hg)).mpr b)
    obtain ⟨z,hz,w⟩ := combine hg hx (by omega)
    exact ⟨_,hz,by rw [← w,← mul_assoc];exact t⟩

end DyadicLift.Seed

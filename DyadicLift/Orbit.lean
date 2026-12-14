import DyadicLift.Corner

/-! The approximate isometries act by translations on the second
error layer after passing to orbit classes. The actual error images,
not only their compressions, are cosets. -/
namespace DyadicLift.Seed
variable {R : Type*} [Ring R] [StarRing R]
variable {K : Seed R} {m : ℕ} {D y x z e g h a b : R}

def Gamma (K : Seed R) (e g : R) : Prop :=
  K.At 1 (g*e-e) ∧ K.SymAt 2 (err 1 g)

lemma gammaOne (K : Seed R) (e : R) : K.Gamma e 1 := by
  constructor
  · rw [one_mul,sub_self];exact K.zeroAt _
  · rw [err,star_one,one_mul,one_mul,sub_self];exact K.symZero _

lemma Gamma.mul (p : K.Gamma e g) (q : K.Gamma e h) : K.Gamma e (g*h) := by
  refine ⟨?_,compose p.2 q.2⟩
  rw [show g*h*e-e=g*(h*e-e)+(g*e-e) by noncomm_ring]
  exact (q.1.lmul _).plus p.1

lemma Gamma.fix (p : K.Gamma e g) (q : K.At 2 x) (ok : K.SymAt 2 (err D (g*(1+x))))
    (a : K.SymAt 2 (D-1)) : K.Gamma e (g*(1+x)) := by
  constructor
  · rw [show g*(1+x)*e-e=(g*e-e)+g*x*e by noncomm_ring]
    exact p.1.plus (((q.lmul _).rmul _).shrink (by omega))
  · have s := ok.sub (a.sand0 (g*(1+x)))
    rwa [show err D (g*(1+x))-star (g*(1+x))*(D-1)*(g*(1+x))=err 1 (g*(1+x)) by
      simp only [err];noncomm_ring] at s

def Reach (K : Seed R) (e a b : R) : Prop :=
  ∃ g, K.Gamma e g ∧ err (1+a) g=b

lemma err_id (a : R) : err (1+a) 1 = a := by simp only [err,star_one,one_mul,mul_one];abel

lemma translate_mod (se : star e=e) (ha : K.SymAt 2 a) (hg : K.Gamma e g) :
    K.SymAt 3 (e*(err (1+a) g-(a+err 1 g))*e) := by
  have q : K.SymAt 2 (err (1+a) 1) := by rwa [err_id]
  have h := compress_add se q hg.1
  rw [one_mul,err_id] at h
  rwa [mul_sub,sub_mul,mul_add,add_mul]

lemma translation (refined : K.Refined) (endAt : K.Ends m)
    (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (ha : K.SymAt 2 a) (hb : K.SymAt 2 b) :
    K.Reach e a b ↔ ∃ g, K.Gamma e g ∧ K.SymAt 3 (e*(b-(a+err 1 g))*e) := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨_,hg,translate_mod se ha hg⟩
  · rintro ⟨g,hg,w⟩
    have r : K.SymAt 2 (err (1+a) 1) := by rwa [err_id]
    have u := compose r hg.2
    rw [one_mul] at u
    have v := (translate_mod se ha hg).sub w
    rw [← sub_mul,← mul_sub,sub_sub_sub_cancel_right] at v
    obtain ⟨x,hx,t⟩ := aim refined endAt se ee tf u hb v
    refine ⟨_,hg.fix (D:=1+a) hx ?_ ?_,t⟩
    · rw [t];exact hb
    · simpa using ha

theorem parallel (refined : K.Refined) (endAt : K.Ends m)
    (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (ha : K.SymAt 2 a) (hb : K.SymAt 2 b) :
    K.Reach e a b ↔ K.Reach e 0 (b-a) := by
  rw [translation refined endAt se ee tf ha hb,
      translation refined endAt se ee tf (K.symZero _) (hb.sub ha)]
  simp only [zero_add,sub_add_eq_sub_sub]

theorem error_add (refined : K.Refined) (endAt : K.Ends m)
    (se : star e=e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (hg : K.Gamma e g) (hh : K.Gamma e h) :
    ∃ u, K.Gamma e u ∧ err 1 u=err 1 g+err 1 h := by
  have t := (translation refined endAt se ee tf (K.symZero _) (hg.2.add hh.2)).mpr
  have v := compress_add se hg.2 hh.1
  have w : K.SymAt 3 (e*(err 1 g+err 1 h-(0+err 1 (g*h)))*e) := by
    rw [zero_add,mul_sub,sub_mul,mul_add,add_mul,← neg_sub]
    exact v.neg
  have z := t ⟨_,hg.mul hh,w⟩
  simpa only [Reach,add_zero] using z

end DyadicLift.Seed

import DyadicLift.Orbit

/-! Even elements of the second layer are attainable, although the
layer before division by the attainable errors can have large exponent. -/
namespace DyadicLift.Seed
variable {R : Type*} [Ring R] [StarRing R]
variable {K : Seed R} {m : ℕ} {a b e g h : R}

theorem twice (refined : K.Refined) (endAt : K.Ends m)
    (ha : K.SymAt 2 a) :
    ∃ x, K.At 2 x ∧ err 1 (1+x)=a+a := by
  obtain ⟨x,hx,rfl⟩ := ha
  have h : err 1 (1+(x+x)) - (tr x+tr x)=tr (star x*x + star x*x) := by
    simp only [err,tr,star_add,star_one,star_mul,star_star]
    noncomm_ring
  have q := hx.starred.mul hx
  have r : K.SymAt 3 (err 1 (1+(x+x)) - (tr x+tr x)) := by
    rw [h];exact (q.plus q).symm.shrink (by omega)
  obtain ⟨z,hz,p⟩ := move refined endAt (by omega) (hx.symm.add hx.symm) r
  obtain ⟨u,hu,t⟩ := combine (hx.plus hx) hz (by omega)
  exact ⟨u,hu,by rwa [← t]⟩

theorem even_error (refined : K.Refined) (endAt : K.Ends m)
    (ha : K.SymAt 2 a) (e : R) :
    ∃ g, K.Gamma e g ∧ err 1 g=a+a := by
  obtain ⟨x,hx,p⟩ := twice refined endAt ha
  refine ⟨1+x,⟨?_,by rw [p];exact ha.add ha⟩,p⟩
  rw [add_mul,one_mul,add_sub_cancel_left]
  exact (hx.rmul _).shrink (by omega)

theorem error_neg (refined : K.Refined) (endAt : K.Ends m)
    (se : star e = e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (hg : K.Gamma e g) :
    ∃ u, K.Gamma e u ∧ err 1 u= -err 1 g := by
  obtain ⟨h,hh,t⟩ := even_error refined endAt hg.2.neg e
  obtain ⟨u,hu,s⟩ := error_add refined endAt se ee tf hg hh
  exact ⟨u,hu,by rw [s,t];abel⟩

/-- Full, uncompressed errors are an additive subgroup, even without
finiteness, and contain twice the symmetrized second power. -/
def errors (refined : K.Refined) (endAt : K.Ends m)
    (se : star e = e) (ee : e*e=e) (tf : K.SymAt 0 (1-e)) : AddSubgroup R where
  carrier := {z | ∃ g, K.Gamma e g ∧ err 1 g=z}
  zero_mem' := ⟨_,gammaOne K e,by simp [err]⟩
  add_mem' := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    exact error_add refined endAt se ee tf hg hh
  neg_mem' := by
    rintro _ ⟨g,hg,rfl⟩
    exact error_neg refined endAt se ee tf hg

theorem orbit (refined : K.Refined) (endAt : K.Ends m)
    (se : star e = e) (ee : e*e=e) (tf : K.SymAt 0 (1-e))
    (ha : K.SymAt 2 a) :
    K.Reach e a b ↔ b-a ∈ errors refined endAt se ee tf := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    have p := ha.sand0 g
    have t : K.SymAt 2 (err (1+a) g) := by
      rw [show err (1+a) g=star g*a*g+err 1 g by simp only [err];noncomm_ring]
      exact p.add hg.2
    have w := (parallel refined endAt se ee tf ha t).mp ⟨g,hg,rfl⟩
    simpa only [Reach,add_zero] using w
  · rintro ⟨g,hg,q⟩
    have p := hg.2
    rw [q] at p
    have u := p.add ha
    rw [sub_add_cancel] at u
    exact (parallel refined endAt se ee tf ha u).mpr ⟨_,hg,by rwa [add_zero]⟩

end DyadicLift.Seed

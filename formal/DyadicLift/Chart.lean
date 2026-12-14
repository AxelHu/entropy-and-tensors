import DyadicLift.Newton

/-! A Cayley chart without inverting 2. This is the polynomial identity
behind counting raw integral congruences, modulo every power of two. -/
namespace DyadicLift
variable {R : Type*} [Ring R] [StarRing R]

theorem cayley {t y : R} (p : y*(1+t)=t+t) :
    star (1+t)*(star y+y)*(1+t)=err 1 (1+(t+t)) := by
  have h := congrArg star p
  rw [star_mul] at h
  rw [mul_add _ (star y) y,add_mul,h,mul_assoc (star (1+t)) y,p]
  simp only [star_add,star_one,err]
  noncomm_ring

omit [StarRing R] in
theorem reverse_chart {t w : R} (p : t*(1-w)=w) :
    w*(1+t)=t → (w+w)*(1+t)=t+t ∧ (t+t)*(1-w)=w+w := by
  intro r
  rw [add_mul,add_mul,r,p]
  exact ⟨rfl,rfl⟩

end DyadicLift

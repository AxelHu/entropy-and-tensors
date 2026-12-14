import DyadicLift.Lift

/-! Integral form of the square-root correction: no division or inverse
is needed when a symmetric half-error is supplied. -/
namespace DyadicLift
variable {R : Type*} [Ring R] [StarRing R]
variable {D y t : R}

def improveHalf (t : R) : R := t*t*t+t*t*t-(t*t+t*t+t*t)

theorem newton (s : star t=t) (a : err D y=t+t) :
    err D (y*(1-t))=improveHalf t := by
  rw [cocycle,a]
  simp only [err,improveHalf,star_sub,star_one,s]
  noncomm_ring

theorem newton_depth {K : Seed R} {n : ℕ} (s : star t=t)
    (a : err D y=t+t) (h : K.At n t) :
    K.At (n+n) (err D (y*(1-t))) := by
  rw [newton s a,improveHalf]
  have b := h.mul h
  have c := b.rmul t
  exact (c.plus c).sub ((b.plus b).plus b)

theorem star_skew {x g : R} (s : star x= -x)
    (a : g*(1-x)=1+x) :
    star (1-x)*(star g*g-1)*(1-x)=0 := by
  have b := congrArg (fun z => star z*z) a
  simp only [star_mul] at b
  rw [show star (1-x)*(star g*g-1)*(1-x)=
    star (1-x)*star g*(g*(1-x))-star (1-x)*(1-x) by noncomm_ring,b]
  simp only [star_add,star_sub,star_one,s]
  noncomm_ring

theorem skew_star {x g : R} (s : star g*g=1)
    (a : g*(1-x)=1+x) : (x+star x)+(x+star x)=0 := by
  have b := congrArg (fun z => star z*z) a
  simp only [star_mul] at b
  rw [← mul_assoc, mul_assoc (star (1-x)) (star g),s,mul_one] at b
  rw [show x+star x+(x+star x)=star (1+x)*(1+x)-star (1-x)*(1-x) by
      simp only [star_add,star_sub,star_one]; noncomm_ring, b,sub_self]

end DyadicLift

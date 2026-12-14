import FourCopies.Splice
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Congruence.Defs

/-! Explicit star-preserving primary projections for arbitrary finite rings. -/
namespace FourCopies
variable (R : Type*) [Ring R] (n : ℕ)

def kill : RingCon R where
  r x y := n*x = n*y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  add' := by
    intro x y z w hx hz
    change (n:R)*x=n*y at hx
    change (n:R)*z=n*w at hz
    show (n:R)*(x+z)=n*(y+w)
    rw [mul_add,mul_add,hx,hz]
  mul' := by
    intro x y z w hx hz
    change (n:R)*x=n*y at hx
    change (n:R)*z=n*w at hz
    show (n:R)*(x*z)=n*(y*w)
    rw [← mul_assoc,hx,← mul_assoc,(Nat.cast_commute n y).eq,mul_assoc,mul_assoc,hz]

abbrev Part := (kill R n).Quotient
def prj := (kill R n).mk'

theorem prj_sur : Function.Surjective (prj R n) := (kill R n).mk'_surjective

theorem prj_eq {x y : R} :
    prj R n x = prj R n y ↔ n*x = n*y := (kill R n).eq

instance [Finite R] : Finite (Part R n) := Finite.of_surjective _ (prj_sur R n)

variable [StarRing R]

instance : StarRing (Part R n) where
  star := Quotient.map' star (by
    intro a b h
    change (n:R)*a=n*b at h
    change (n:R)*star a=n*star b
    have v := congrArg star h
    simpa only [star_mul,star_natCast,(Nat.cast_commute n (star a)).eq,
      (Nat.cast_commute n (star b)).eq] using v)
  star_involutive := by
    intro a
    obtain ⟨x,rfl⟩ := prj_sur R n a
    change prj R n (star (star x)) = _
    rw [star_star]
  star_mul := by
    intro a b
    obtain ⟨x,rfl⟩ := prj_sur R n a
    obtain ⟨y,rfl⟩ := prj_sur R n b
    change prj R n (star (x*y)) = prj R n (star y * star x)
    rw [star_mul]
  star_add := by
    intro a b
    obtain ⟨x,rfl⟩ := prj_sur R n a
    obtain ⟨y,rfl⟩ := prj_sur R n b
    change prj R n (star (x+y)) = prj R n (star x + star y)
    rw [star_add]

theorem prj_star : Preserves (prj R n) := fun _ => rfl

omit [StarRing R] in
theorem complementary (m : ℕ) (h : (n:R)*m = 0) (q : Nat.Coprime n m) :
    Split (prj R n) (prj R m) := by
  let a := (n.gcdA m : R)
  let b := (n.gcdB m : R)
  have e : a*n+b*m = (1:R) := by
    rw [← (Nat.cast_commute n a).eq,← (Nat.cast_commute m b).eq]
    have s := congrArg (fun z : ℤ => (z:R)) (Nat.gcd_eq_gcd_ab n m)
    simpa only [q.gcd_eq_one,Int.natCast_one,Int.cast_one,Int.cast_add,Int.cast_mul,
      Int.cast_natCast] using s.symm
  have g : ∀ x : R, a*(n*x)+b*(m*x) = x := fun x => by
    rw [← mul_assoc,← mul_assoc,← add_mul,e,one_mul]
  constructor
  · intro x y
    obtain ⟨u,rfl⟩ := prj_sur R n x
    obtain ⟨v,rfl⟩ := prj_sur R m y
    have hm : (m:R)*n=0 := (Nat.cast_commute m (n:R)).eq.trans h
    have ax (z : R) : (n:R)*(b*(m*z))=0 := by
      rw [← mul_assoc,(Nat.cast_commute n b).eq,mul_assoc,← mul_assoc (n:R),h,zero_mul,
        mul_zero]
    have bx (z : R) : (m:R)*(a*(n*z))=0 := by
      rw [← mul_assoc,(Nat.cast_commute m a).eq,mul_assoc,← mul_assoc (m:R),hm,zero_mul,
        mul_zero]
    refine ⟨a*(n*u)+b*(m*v),(prj_eq _ _).mpr ?_,(prj_eq _ _).mpr ?_⟩
    · conv_rhs => rhs; rw [← g u]
      rw [mul_add,mul_add,ax,ax]
    · conv_rhs => rhs; rw [← g v]
      rw [mul_add,mul_add,bx,bx]
  · intro x y hx hy
    have a₀ := (prj_eq _ _).mp hx
    have b₀ := (prj_eq _ _).mp hy
    exact (g x).symm.trans ((by rw [a₀,b₀]) : a*(n*x)+b*(m*x) = a*(n*y)+b*(m*y)) |>.trans (g y)

omit [StarRing R] in
theorem factor_zero (m : ℕ) (h : (n:R)*m=0) : (m:Part R n)=0 := by
  rw [← map_natCast (prj R n),← map_zero (prj R n),prj_eq,h,mul_zero]

end FourCopies

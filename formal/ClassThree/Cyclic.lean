import ClassThree.Tensor

/-! # Incidence in the fourth plane converts the Hall-Witt identity to the cyclic law -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G L : Type*} [Group G] [Low G] [CommGroup L] {A B C D : Subgroup G}

namespace Frame
variable (s : Frame A B C D L) [Finite G]

lemma rotate (x y z : L) :
    T (s.Y x) (s.Z y) (s.X z) = (pol s.f x y z).val := by
  have e := trivialT s.h.cd' (s.u.ap x).2 (s.v.ap y).2 (s.u.ap z).2
  rw [s.u.lift,s.v.lift,s.u.lift z,
    tm1,ts1 (s.u.a x).property.2,mul_one,tm2,ts2 (s.v.a y).property.2,mul_one,
    tm3,ts3 (s.u.a z).property.2,mul_one] at e
  simp only [tm1,tm2,tm3,ti1,ti2,ti3,
    trivialT s.h.ca (s.u.ax x) (s.u.ax y) (s.u.ax z),
    trivialT s.h.ca (s.u.ax x) (s.u.ax y) (s.u.ay z).1,
    trivialT s.h.cb (s.v.ax x) (s.v.ay y).1 (s.v.ax z),
    trivialT s.h.ca (s.u.ay x).1 (s.u.ax y) (s.u.ax z),
    trivialT s.h.ca (s.u.ay x).1 (s.u.ax y) (s.u.ay z).1,
    trivialT s.h.cc (s.u.ay x).2 (s.v.ay y).2 (s.u.ay z).2,
    inv_one,one_mul,mul_one,inv_inv] at e
  rw [s.mirrored] at e
  exact mul_inv_eq_one.mp e

lemma cyclic : Cyclic s.f := by
  intro x y z
  apply Subtype.ext
  change (pol s.f x y z).val * (pol s.f y z x).val * (pol s.f z x y).val = 1
  have e := tCyclic (s.X x) (s.Y y) (s.Z z)
  rw [← s.pf,s.order y x,s.rotate,tswap (s.X x) (s.Z z),s.mirrored,
    s.order x z,inv_inv] at e
  exact e

end Frame
end ClassThree

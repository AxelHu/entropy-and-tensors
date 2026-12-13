import ClassThree.Symmetry

/-! # Computing the common polar tensor two ways -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G L : Type*} [Group G] [Low G] [CommGroup L] {A B C D : Subgroup G}

namespace Frame
variable (s : Frame A B C D L)

lemma pf (x y z : L) :
    ((pol s.f x y) z).val = T (s.X y) (s.Y x) (s.Z z) := by
  change ⁅(s.u.a (x*y)).val,s.Z z⁆ /
    (⁅(s.u.a x).val,s.Z z⁆ * ⁅(s.u.a y).val,s.Z z⁆) = _
  rw [s.u.polar,cpair' (tc _ _ _),cpair' (second_iff.mp (s.u.a y).property.2 _),
    (toCenter (second_iff.mp (low (s.X y) (s.Y x)) (s.Z z)) _).symm.eq,mul_div_cancel_right]
  rfl

lemma pg (x y z : L) :
    ((pol s.g x y) z).val = (T (s.X y) (s.Z x) (s.Y z))⁻¹ := by
  change ⁅(s.v.a (x*y)).val,s.Y z⁆⁻¹ /
    (⁅(s.v.a x).val,s.Y z⁆⁻¹ * ⁅(s.v.a y).val,s.Y z⁆⁻¹) = _
  rw [s.v.polar,cpair' (tc _ _ _),cpair' (second_iff.mp (s.v.a y).property.2 _),
    (toCenter (second_iff.mp (s.v.a x).property.2 _) _).eq,mul_inv_rev,mul_inv_rev,
    mul_div_cancel_right]
  rfl

lemma same [Finite G] (x y : L) : pol s.f x y = pol s.g x y := by
  have h : s.f (x*y) / s.g (x*y) = (s.f x / s.g x) * (s.f y / s.g y) := by
    apply MonoidHom.ext
    intro z
    rw [MonoidHom.mul_apply,s.sym (x*y),s.sym x,s.sym y,map_mul]
  unfold pol
  rw [div_eq_div_iff_mul_eq_mul, mul_comm (s.g (x*y))]
  rw [div_mul_div_comm,div_eq_div_iff_mul_eq_mul] at h
  exact h

omit [Low G] in
lemma order (x y : L) : pol s.f x y = pol s.f y x := by
  rw [pol,pol,mul_comm x y,mul_comm (s.f x)]

lemma mirrored [Finite G] (x y z : L) :
    T (s.X x) (s.Z y) (s.Y z) = ((pol s.f x y z).val)⁻¹ := by
  rw [s.order, s.same,s.pg,inv_inv]

end Frame
end ClassThree

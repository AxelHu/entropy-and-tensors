import ClassThree.Pair
import ClassThree.Polar

/-! # A symmetric difference measured by transport between the two outer planes -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G L : Type*} [Group G] [Low G] [CommGroup L] {A B C D : Subgroup G}

omit [Low G] in
lemma right_red {a b : G} (he : red G a = red G b) (x : G) : ⁅x,a⁆ = ⁅x,b⁆ := by
  rw [flip a x,red_eq he,commutatorElement_inv]

lemma braid_swap [Finite G] (h : Minimal A B C D)
    {x y u v : G} (hu : u ∈ second G) (hv : v ∈ second G)
    (com : Commute x y) (com' : Commute (x*u) (y*v)) : ⁅u,y⁆ = ⁅v,x⁆ := by
  have ku : u*y = ⁅u,y⁆ * (y*u) := by rw [commutatorElement_def]; group
  have kv : v*x = ⁅v,x⁆ * (x*v) := by rw [commutatorElement_def]; group
  have e := com'.eq
  rw [← mul_assoc,mul_assoc x u y,ku,← mul_assoc x ⁅u,y⁆,
    (toCenter (second_iff.mp hu y) x).symm.eq,
    ← mul_assoc (y*v),mul_assoc y v x,kv,← mul_assoc y ⁅v,x⁆,
    (toCenter (second_iff.mp hv x) y).symm.eq] at e
  simp only [mul_assoc] at e
  rw [← mul_assoc y x,com.symm.eq,(h.secComm hv hu).eq] at e
  simp only [mul_assoc] at e
  exact mul_right_cancel e

namespace Frame
variable (s : Frame A B C D L)
def d (x : L) := (s.P x)⁻¹ * s.Q x
def k (x : L) := s.Y x * (s.Z x)⁻¹
def m (x : L) := (s.u.a x).val⁻¹ * (s.v.a x).val

omit [Low G] in
lemma dm (x : L) : s.d x ∈ D := D.mul_mem (D.inv_mem (s.u.ap x).2) (s.v.ap x).2
omit [Low G] in
lemma km (x : L) : s.k x ∈ C := C.mul_mem (s.u.ay x).2 (C.inv_mem (s.v.ay x).2)
omit [Low G] in
lemma mm (x : L) : s.m x ∈ second G :=
  (second G).mul_mem ((second G).inv_mem (s.u.a x).property.2) (s.v.a x).property.2

omit [Low G] in
lemma de (x : L) : s.d x = (s.u.a x).val⁻¹ * s.k x * (s.v.a x).val := by
  rw [d,k,s.u.lift,s.v.lift]
  group

omit [Low G] in
lemma redD (x : L) : red G (s.d x) = red G (s.k x * s.m x) := by
  rw [s.de,m,map_mul,map_mul,map_mul,map_mul,
    (toCenter (redSec ((second G).inv_mem (s.u.a x).property.2)) _).eq,mul_assoc]

lemma agree [Finite G] (x y : L) : ⁅s.k x,s.k y⁆ = 1 ∧ ⁅s.d x,s.d y⁆ = 1 := by
  apply apart s.h.cc s.h.cd' s.h.cd (mulComm (s.km x) (s.km y))
    (mulComm (s.dm x) (s.dm y)) (low _ _) (low _ _)
  rw [red_eq (s.redD x),right_red (s.redD y),red_local _ _ (s.mm x) (s.mm y)]

lemma balance [Finite G] (x y : L) : ⁅s.m x,s.k y⁆ = ⁅s.m y,s.k x⁆ := by
  apply braid_swap s.h (s.mm x) (s.mm y)
    (commutatorElement_eq_one_iff_commute.mp (s.agree x y).1)
  rw [← commutatorElement_eq_one_iff_commute,←red_eq (s.redD x),
    ←right_red (s.redD y),(s.agree x y).2]

omit [Low G] in
lemma mval (x y : L) : ⁅s.m x,s.k y⁆ = ((s.f x / s.g x) y).val := by
  have ha := (s.u.a x).property.2
  have hb := (s.v.a x).property.2
  have za := commutatorElement_eq_one_iff_commute.mpr (s.u.ctr x (s.u.ay y).1)
  have zb := commutatorElement_eq_one_iff_commute.mpr (s.v.ctr x (s.v.ay y).1)
  have ia : ∀ z : G, ⁅(s.u.a x).val⁻¹,z⁆ = ⁅(s.u.a x).val,z⁆⁻¹ := by
    intro z
    apply mul_right_cancel (b := ⁅(s.u.a x).val,z⁆)
    rw [← cpair' (second_iff.mp ha z),inv_mul_cancel,inv_mul_cancel]
    simp
  have ib : ⁅(s.v.a x).val,(s.Z y)⁻¹⁆ = ⁅(s.v.a x).val,s.Z y⁆⁻¹ :=
    map_inv (cms _ hb) _
  have ic : ⁅(s.u.a x).val,(s.Z y)⁻¹⁆ = ⁅(s.u.a x).val,s.Z y⁆⁻¹ :=
    map_inv (cms _ ha) _
  change _ = ⁅(s.u.a x).val,s.Z y⁆ / ⁅(s.v.a x).val,s.Y y⁆⁻¹
  rw [m,cpair' (second_iff.mp hb _),ia,k,cpair (second_iff.mp ha _),
    cpair (second_iff.mp hb _),za,ic,ib,zb]
  simp [div_eq_mul_inv]

lemma sym [Finite G] (x y : L) : (s.f x / s.g x) y = (s.f y / s.g y) x :=
  Subtype.ext ((s.mval x y).symm.trans ((s.balance x y).trans (s.mval y x)))

end Frame
end ClassThree

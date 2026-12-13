import ClassThree.Price

/-! # Class-three trilinearity and the cyclic law -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G L : Type*} [Group G] [Low G] [CommGroup L] {A B C D : Subgroup G}

def T (x y z : G) := ⁅⁅x,y⁆,z⁆

lemma tc (x y z : G) : T x y z ∈ center G := second_iff.mp (low x y) z

lemma tm1 (u v x y : G) : T (u*v) x y = T u x y * T v x y := by
  have e : red G ⁅u*v,x⁆ = red G (⁅u,x⁆ * ⁅v,x⁆) := by
    have h := redSec (low v x)
    rw [map_commutatorElement] at h
    rw [map_commutatorElement,map_mul,cpair' h,map_mul,map_commutatorElement,
      map_commutatorElement]
  exact (red_eq e y).trans (cpair' (tc _ _ _))

lemma tm2 (x u v y : G) : T x (u*v) y = T x u y * T x v y := by
  have e : red G ⁅x,u*v⁆ = red G (⁅x,u⁆ * ⁅x,v⁆) := by
    have h := redSec (low x v)
    rw [map_commutatorElement] at h
    rw [map_commutatorElement,map_mul,cpair h,map_mul,map_commutatorElement,
      map_commutatorElement]
  exact (red_eq e y).trans (cpair' (tc _ _ _))

lemma tm3 (x y u v : G) : T x y (u*v) = T x y u * T x y v := cpair (tc x y v)

lemma ti1 (x y z : G) : T x⁻¹ y z = (T x y z)⁻¹ :=
  map_inv (MonoidHom.mk' (fun u => T u y z) (fun u v => tm1 u v y z)) x

lemma ti2 (x y z : G) : T x y⁻¹ z = (T x y z)⁻¹ :=
  map_inv (MonoidHom.mk' (fun u => T x u z) (fun u v => tm2 x u v z)) y

lemma ti3 (x y z : G) : T x y z⁻¹ = (T x y z)⁻¹ :=
  map_inv (cms ⁅x,y⁆ (low x y)) z

lemma tswap (x y z : G) : T y x z = (T x y z)⁻¹ := by
  unfold T
  rw [flip x y]
  have d : ⁅⁅x,y⁆,z⁆⁻¹ * ⁅⁅x,y⁆,z⁆ = 1 := inv_mul_cancel _
  apply mul_right_cancel (b := ⁅⁅x,y⁆,z⁆)
  rw [← cpair' (tc x y z),inv_mul_cancel,d]
  simp

lemma trivialT (h : Clear A) {x y z : G} (a : x ∈ A) (b : y ∈ A) (c : z ∈ A) :
    T x y z = 1 := h _ (mulComm (mulComm a b) c) (tc x y z)

omit [Low G] in
lemma ts1 {s : G} (h : s ∈ second G) (y z : G) : T s y z = 1 :=
  commutatorElement_eq_one_iff_commute.mpr (toCenter (second_iff.mp h y) z)

lemma ts2 {s : G} (h : s ∈ second G) (x z : G) : T x s z = 1 := by
  rw [tswap s x z,ts1 h,inv_one]

omit [Low G] in
lemma ts3 {s : G} (h : s ∈ second G) (x y : G) : T x y s = 1 :=
  commutatorElement_eq_one_iff_commute.mpr (gone h
    (commutator_mem_commutator (mem_top x) (mem_top y))).symm

lemma tCyclic (x y z : G) : T x y z * T y z x * T z x y = 1 := by
  have e : (T x y z)⁻¹ =
      x * z * T z⁻¹ x⁻¹ y * z⁻¹ * y * T y⁻¹ z x⁻¹ * y⁻¹ * x⁻¹ := by
    simp [T,commutatorElement_def,mul_assoc]
  rw [ti1,ti2,ti1,ti3,inv_inv,inv_inv,
    (toCenter (tc z x y) (x*z)).symm.eq, (toCenter (tc y z x) _).symm.eq] at e
  group at e
  rw [mul_assoc,← e]; simp

end ClassThree

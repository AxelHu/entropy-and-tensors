import ClassThree.Cyclic
import ClassThree.Bridge

/-! # Charging the fibers to the missing edge -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G L : Type*} [Group G] [Low G] [CommGroup L] {A B C D : Subgroup G}

namespace Frame
variable (s : Frame A B C D L)

lemma recover (x : L) : π A (s.d x) = (π A (s.Z x))⁻¹ := by
  rw [d,s.v.lift,map_mul,map_inv,hide (s.u.ap x).1,map_mul,map_mul,map_inv,
    hide (s.u.ax x),hide' A (s.v.a x).property.2,inv_one,one_mul,one_mul,mul_one]

lemma inject [Finite G] : Function.Injective s.d := by
  intro x y e
  have t := congrArg (π A) e
  rw [s.recover,s.recover,inv_inj] at t
  exact s.v.iy (s.h.left.cross.unique (s.v.ay x) (s.v.ay y) t)

omit [Low G] in
lemma pass {x t : L} (ht : s.f x t = 1) : Commute (s.u.a x).val (s.k t) :=
  (s.u.ctr x (s.u.ay t).1).mul_right
    (commutatorElement_eq_one_iff_commute.mp
      (show ⁅(s.u.a x).val,s.Z t⁆ = 1 from congrArg Subtype.val ht)).inv_right

omit [Low G] in
lemma fiber [Finite G] (x y : L) (h1 : s.f x = s.f y) (h2 : s.g x = s.g y)
    (h3 : s.f x x = 1) (h4 : s.f x y = 1) :
    s.d x / s.d y ∈ C ⊓ D := by
  refine ⟨?_,D.div_mem (s.dm x) (s.dm y)⟩
  have ha : s.u.a x = s.u.a y := s.inj1 h1
  have hb : s.v.a x = s.v.a y := s.inj2 (inv_injective h2)
  have e : s.d x / s.d y = s.k x / s.k y := by
    calc
      _ = (s.u.a x).val⁻¹ * (s.k x / s.k y) * (s.u.a x).val := by
        rw [s.de,s.de,←ha,←hb]; simp only [div_eq_mul_inv]; group
      _ = _ := by
        rw [div_eq_mul_inv,mul_assoc,←((s.pass h3).mul_right (s.pass h4).inv_right).eq,inv_mul_cancel_left]
  rw [e]
  exact C.div_mem (s.km x) (s.km y)

lemma fibers [Finite G] [Finite L] (J : Subgroup L) (V : Subgroup (L →* center G))
    (e : ∀ x ∈ J, s.f x = s.g x) (mem : ∀ x ∈ J, s.f x ∈ V)
    (an : ∀ a ∈ V, ∀ x ∈ J, a x = 1) :
    Nat.card J ≤ Nat.card V * Nat.card (C ⊓ D : Subgroup G) ∧
    (Nat.card V * Nat.card (C ⊓ D : Subgroup G) ≤ Nat.card J → Fill A B C D) := by
  classical
  let p : J → V := fun x => ⟨s.f x.val,mem x x.property⟩
  let q := Function.invFun p
  have t (x : J) : p (q (p x)) = p x := Function.invFun_eq ⟨x,rfl⟩
  have u (x : J) : s.d x / s.d (q (p x)) ∈ C ⊓ D := by
    have h : s.f x = s.f (q (p x)) := congrArg Subtype.val (t x).symm
    exact s.fiber _ _ h (by rw [←e x x.property,←e _ (q (p x)).property,h])
      (an _ (mem x x.property) x x.property) (an _ (mem x x.property) _ (q (p x)).property)
  let k : J → V × (C ⊓ D : Subgroup G) :=
    fun x => (p x,⟨s.d x / s.d (q (p x)),u x⟩)
  rw [← Nat.card_prod]
  have inj : Function.Injective k := by
    intro x y he
    have e1 : p x = p y := congrArg Prod.fst he
    have e2 : s.d x / s.d (q (p x)) = s.d y / s.d (q (p y)) :=
      congrArg (fun r => r.2.val) he
    rw [e1] at e2
    exact Subtype.ext (s.inject (div_left_injective e2))
  refine ⟨Nat.card_le_card_of_injective k inj,?_⟩
  intro hc t ht
  have e1 : s.d 1 = 1 := by simp [d]
  have b := u 1
  change s.d 1 / s.d (q (p 1)) ∈ C ⊓ D at b
  rw [e1,one_div] at b
  obtain ⟨x,hx⟩ := (inj.bijective_of_nat_card_le hc).2
    (p 1,⟨t * (s.d (q (p 1)))⁻¹,(C ⊓ D : Subgroup G).mul_mem ht b⟩)
  have r : p x = p 1 := congrArg Prod.fst hx
  have eq : s.d x / s.d (q (p x)) = t * (s.d (q (p 1)))⁻¹ :=
    congrArg (fun y => y.2.val) hx
  rw [r,div_eq_mul_inv] at eq
  have dt : s.d x = t := mul_right_cancel eq
  have fx : s.f x = s.f 1 := congrArg Subtype.val r
  have gx : s.g x = s.g 1 := by rw [← e x x.property,←e 1 J.one_mem,fx]
  have a : (s.u.a 1).val = 1 := by simpa using (s.u.lift 1).symm
  have b : (s.v.a 1).val = 1 := by simpa using (s.v.lift 1).symm
  have yt := s.de x
  rw [show s.u.a x = s.u.a 1 from s.inj1 fx,show s.v.a x = s.v.a 1 from
    s.inj2 (inv_injective gx),a,b,inv_one,one_mul,mul_one] at yt
  exact ⟨⟨s.Y x,s.u.ay _,(s.Z x)⁻¹,(B ⊓ C : Subgroup G).inv_mem (s.v.ay _),yt.symm.trans dt⟩,
    ⟨(s.P x)⁻¹,(A ⊓ D : Subgroup G).inv_mem (s.u.ap _),s.Q x,s.v.ap _,dt⟩⟩

end Frame
end ClassThree

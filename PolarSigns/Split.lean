import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Tactic.Abel

/-!
Projectors and isotropic splittings for one link at a time. This
applies to self-pairings and mixed pairings on different sites.
-/
namespace PolarSigns
variable {X Y T : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T]

def IsSplit (B : X →+ Y →+ T) (e : X →+ X) (f : Y →+ Y) :=
    (∀ x y, B (e x) (f y) = 0) ∧ (∀ x y, B (x - e x) (y - f y) = 0)

def Complementary (B : X →+ Y →+ T) (e : X →+ X) (f : Y →+ Y) :=
  ∀ x y, B (e x) y + B x (f y) = B x y

theorem split_link (B : X →+ Y →+ T) (nd : Function.Injective B)
    (e : X →+ X) (f : Y →+ Y) :
    IsSplit B e f ↔ Complementary B e f ∧ ∀ x, e (e x) = e x := by
  have expand (x : X) (y : Y) : B (x - e x) (y - f y) =
      (B x y - (B (e x) y + B x (f y))) + B (e x) (f y) := by
    simp only [map_sub,AddMonoidHom.sub_apply]
    abel
  constructor
  · rintro ⟨h,k⟩
    have H : Complementary B e f := by
      intro x y
      have q := k x y
      rw [expand,h,add_zero] at q
      exact (sub_eq_zero.mp q).symm
    refine ⟨H,fun x => nd ?_⟩
    ext y
    simpa only [h,add_zero] using H (e x) y
  · rintro ⟨h,k⟩
    have H (x : X) (y : Y) : B (e x) (f y) = 0 := by
      have q := h (e x) y
      rw [k] at q
      exact add_left_cancel (q.trans (add_zero _).symm)
    exact ⟨H,fun x y => by rw [expand,h,H,sub_self,zero_add]⟩

theorem split_subgroup (L : AddSubgroup X) (e : X →+ X)
    (h : ∀ x, e (e x) = e x) :
    (∀ x ∈ L, e x ∈ L) ↔
    ∀ x ∈ L, ∃ u ∈ L, ∃ v ∈ L, x = u + v ∧ e u = u ∧ e v = 0 := by
  constructor
  · intro hp x hx
    exact ⟨e x,hp x hx,x-e x,L.sub_mem hx (hp x hx),by abel,h x,by rw [map_sub,h,sub_self]⟩
  · intro hp x hx
    obtain ⟨u,hu,v,_,eq,he,hv⟩ := hp x hx
    rwa [eq,map_add,he,hv,add_zero]

theorem summands_unique (e : X →+ X) {u v a b : X}
    (hu : e u = u) (hv : e v = 0) (ha : e a = a) (hb : e b = 0)
    (eq : u + v = a + b) : u = a ∧ v = b := by
  have h := congrArg e eq
  rw [map_add,map_add,hu,hv,ha,hb,add_zero,add_zero] at h
  exact ⟨h,add_left_cancel (h ▸ eq : a + v = a + b)⟩

end PolarSigns

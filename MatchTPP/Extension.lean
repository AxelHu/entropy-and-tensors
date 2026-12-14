import MatchTPP.Axes
import Mathlib.Tactic.Group

/-! Adjoining axes to a fixed ambient group by a central cocycle. -/
noncomputable section
namespace MatchTPP
open Subgroup DigitTPP Multiplicative
variable {U V W G : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Group G]

structure Join (B : U →+ V →+ W) (G : Type*) [Group G] where
  send : Multiplicative W →* G
  inj : Function.Injective send
  central : ∀ w, send w ∈ center G
  derived : ∀ w, send w ∈ commutator G

namespace Join
variable {B : U →+ V →+ W} (s : Join B G)

@[ext] structure E (s : Join B G) where
  u : U
  v : V
  t : G

def c (a : U) (b : V) := s.send (ofAdd (B a b))

instance : One s.E := ⟨⟨0,0,1⟩⟩
instance : Mul s.E := ⟨fun a b => ⟨a.u+b.u, a.v+b.v, a.t*b.t*s.c a.u b.v⟩⟩
instance : Inv s.E := ⟨fun a => ⟨-a.u,-a.v,a.t⁻¹*s.c a.u a.v⟩⟩

@[simp] lemma mu (a b : s.E) : (a*b).u = a.u+b.u := rfl
@[simp] lemma mv (a b : s.E) : (a*b).v = a.v+b.v := rfl
@[simp] lemma mt (a b : s.E) : (a*b).t = a.t*b.t*s.c a.u b.v := rfl
@[simp] lemma iu (a : s.E) : (a⁻¹).u = -a.u := rfl
@[simp] lemma iv (a : s.E) : (a⁻¹).v = -a.v := rfl
@[simp] lemma it (a : s.E) : (a⁻¹).t = a.t⁻¹*s.c a.u a.v := rfl
@[simp] lemma ou : (1 : s.E).u = 0 := rfl
@[simp] lemma ov : (1 : s.E).v = 0 := rfl
@[simp] lemma ot : (1 : s.E).t = 1 := rfl
@[simp] lemma cl (b : V) : s.c 0 b = 1 := by simp [c]
@[simp] lemma cr (a : U) : s.c a 0 = 1 := by simp [c]
lemma addl (a a' : U) (b : V) : s.c (a+a') b = s.c a b * s.c a' b := by simp [c]
lemma addr (a : U) (b b' : V) : s.c a (b+b') = s.c a b * s.c a b' := by simp [c]
lemma centralC (a : U) (b : V) (g : G) : Commute (s.c a b) g :=
  (mem_center_iff.mp (s.central _) g).symm

instance : Group s.E where
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_assoc a b z := by
    apply E.ext <;> simp [add_assoc,s.addl,s.addr,mul_assoc]
    rw [← mul_assoc (s.c a.u b.v) z.t,(s.centralC _ _ z.t).eq]
    simp only [mul_assoc]
    rw [← mul_assoc (s.c a.u b.v) (s.c a.u z.v),
      (s.centralC b.u z.v (s.c a.u b.v * s.c a.u z.v)).eq]
  inv_mul_cancel a := by
    apply E.ext <;> simp
    rw [mul_assoc a.t⁻¹,(s.centralC _ _ a.t).eq,inv_mul_cancel_left]
    simp [c]

def asProd : s.E ≃ (U × V) × G :=
  ⟨fun x => ((x.u,x.v),x.t),fun x => ⟨x.1.1,x.1.2,x.2⟩,fun _ => rfl,fun _ => rfl⟩

instance [Finite U] [Finite V] [Finite G] : Finite s.E :=
  Finite.of_equiv _ s.asProd.symm

theorem size : Nat.card s.E = Nat.card U * Nat.card V * Nat.card G := by
  rw [Nat.card_congr s.asProd,Nat.card_prod,Nat.card_prod]

def axes : Axes.E B →* s.E :=
  MonoidHom.mk' (fun x => ⟨x.u,x.v,s.send (ofAdd x.w)⟩)
    (by intro a b; apply E.ext <;> simp [c])

lemma axes_inj : Function.Injective s.axes := by
  intro x y h
  apply Axes.E.ext
  · exact congrArg E.u h
  · exact congrArg E.v h
  exact ofAdd.injective (s.inj (congrArg E.t h))

def inc : G →* s.E :=
  MonoidHom.mk' (fun g => ⟨0,0,g⟩) (by intro x y; apply E.ext <;> simp)

lemma inc_inj : Function.Injective s.inc := fun _ _ h => congrArg E.t h

theorem action (g : G) (x : s.E) : x * s.inc g * x⁻¹ = s.inc (x.t * g * x.t⁻¹) := by
  apply E.ext <;> simp [inc,c,mul_assoc]

end Join
end MatchTPP

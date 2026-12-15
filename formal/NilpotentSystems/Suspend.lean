import NilpotentSystems.Shears

/-! Suspending a polynomial by its endomorphism variable costs one degree and creates a primitive. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {X A : Type} [AddCommGroup X] [AddCommGroup A] {d : ℕ} {P : X → A}

abbrev Up (X A : Type) [AddCommGroup A] := X × (A →+ A)

def suspend (P : X → A) (z : Up X A) := z.2 (P z.1)

lemma suspended (hp : Poly d P) : Poly (d+1) (suspend P) := by
  induction d generalizing P with
  | zero =>
    rw [Poly] at hp
    apply poly_succ.mpr
    intro h
    rw [Poly]
    intro x y
    simp only [diff,suspend,Prod.fst_add,Prod.snd_add,AddMonoidHom.add_apply,
      hp (x.1+h.1) x.1,hp (y.1+h.1) y.1,hp x.1 y.1,add_sub_cancel_left]
  | succ d ih =>
    apply poly_succ.mpr
    intro h
    have h₁ := ih (poly_succ.mp hp h.1)
    have h₂ := (hp.affine (AddMonoidHom.fst X (A →+ A)) h.1).map h.2
    convert h₁.add h₂ using 1
    funext z
    simp only [diff,suspend,Prod.fst_add,Prod.snd_add,AddMonoidHom.add_apply,map_sub,
      show AddMonoidHom.fst X (A →+ A) z = z.1 from rfl]
    abel

lemma unsuspend (P : X → A) (z : Up X A) :
    diff (suspend P) (0,AddMonoidHom.id A) z = P z.1 := by
  simp [diff,suspend]

namespace Motion

lemma recover {B : Type} [AddCommGroup B] {π : B →+ Up X A} {x : B}
    (h : π x = (0,AddMonoidHom.id A)) (hq : Poly d (suspend P ∘ π))
    (hp : Poly d (fun z => P (π z).1)) :
    ⁅(⟨x,fun _ => 0,poly_const _ _⟩ : Motion d B A),shear hq⁆ = shear hp := by
  refine Motion.ext (base_comm _ _) ?_
  rw [value_comm]
  funext z
  change suspend P (π (z+x)) - suspend P (π z) - ((0:A)-0) = P (π z).1
  rw [map_add,h,sub_self,sub_zero]
  exact unsuspend P _

end Motion

end NilpotentSystems

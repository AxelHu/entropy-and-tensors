import MatchTPP.Extension
import MatchTPP.Action
import MatchTPP.Reverse
import Mathlib.GroupTheory.Abelianization.Defs

/-! The construction preserves the derived subgroup and its entire conjugation image. -/
noncomputable section
namespace MatchTPP
open Subgroup DigitTPP Multiplicative
variable {U V W G I : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Group G]
namespace Join
variable {B : U →+ V →+ W} (s : Join B G)

def quotient : s.E →* Multiplicative (U × V) × Abelianization G :=
  MonoidHom.mk' (fun x => (ofAdd (x.u,x.v),Abelianization.of x.t)) (by
    intro x y
    apply Prod.ext
    · rfl
    have h : s.c x.u y.v ∈ commutator G := s.derived _
    rw [← Abelianization.ker_of,MonoidHom.mem_ker] at h
    simp [h])

theorem preserve : commutator s.E = (commutator G).map s.inc := by
  apply le_antisymm
  · have low : commutator s.E ≤ s.quotient.ker := by
      apply commutator_le.mpr
      intro x _ y _
      rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    intro x hx
    have h : (ofAdd (x.u,x.v),Abelianization.of x.t) = (ofAdd (0,0),1) := low hx
    rw [Prod.mk.injEq] at h
    have e := ofAdd.injective h.1
    rw [Prod.mk.injEq] at e
    refine ⟨x.t,?_,?_⟩
    · rw [← Abelianization.ker_of]; exact h.2
    apply E.ext
    · exact e.1.symm
    · exact e.2.symm
    · rfl
  rw [map_le_iff_le_comap]
  apply commutator_le.mpr
  intro x _ y _
  rw [mem_comap,map_commutatorElement]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

theorem pack {x : I → U} {y : I → V} (h : Matching B x y) :
    UniqueTriple (s.axes ∘ Axes.X B) (s.axes ∘ Axes.Y B) (s.axes ∘ Axes.Z B x y) := by
  intro u u' v v' i j e
  apply (Axes.equivalence B x y).mpr h
  apply s.axes_inj
  simpa only [map_mul,map_inv,map_one,Function.comp_apply] using e

end Join

def host (G : Type*) [Group G] (B : U →+ V →+ Additive (fixed G).W) : Join B G where
  send := MonoidHom.mk' (fun w => w.toAdd.toMul.val.val) (fun _ _ => rfl)
  inj := fun _ _ h => toAdd.injective (Additive.toMul.injective (Subtype.ext (Subtype.ext h)))
  central := fun w => (mem_subgroupOf.mp w.toAdd.toMul.property).2
  derived := fun w => (mem_subgroupOf.mp w.toAdd.toMul.property).1

theorem realize {e : ℕ} [NeZero e] {κ : Type*} [Fintype κ]
    (ann : ∀ w : Additive (fixed G).W, e • w = 0)
    {r : I → κ → ℕ} {c : I → κ → Additive (fixed G).W}
    (h : Matching (dotN κ _) r c) :
    let s := host G (pairing κ ann)
    ∃ (x : (κ → ZMod e) → s.E) (y : (κ → Additive (fixed G).W) → s.E) (z : I → s.E),
      UniqueTriple x y z ∧ Nat.card s.E =
        Nat.card (κ → ZMod e) * Nat.card (κ → Additive (fixed G).W) * Nat.card G ∧
      commutator s.E = (commutator G).map s.inc ∧
      ∀ g u, u * s.inc g * u⁻¹ = s.inc (u.t*g*u.t⁻¹) := by
  let s := host G (pairing κ ann)
  exact ⟨_,_,_,s.pack ((Axes.equivalence _ _ _).mp (reverse ann h).1),
    s.size,s.preserve,s.action⟩

end MatchTPP

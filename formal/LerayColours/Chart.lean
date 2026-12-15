import LerayColours.Basis
import Mathlib.Data.Finset.Preimage

/-! Renaming labels and adding a fixed mandatory set. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

structure Chart (V W : Type*) where
  e : V ↪ W
  B : Finset W
  apart : ∀ v, e v ∉ B

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {k : Type*} [Field k]
  {P : Family V} {n d : ℕ}

namespace Chart
variable (c : Chart V W)

def lift (s : Finset V) := s.map c.e ∪ c.B
def push (P : Family V) : Family W := c.lift '' P

def undo (u : Finset W) : Finset V := u.preimage c.e c.e.injective.injOn

omit [DecidableEq V] [DecidableEq W] in
lemma away (s : Finset V) : Disjoint (s.map c.e) c.B := by
  apply disjoint_left.mpr
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_map.mp hv
  exact c.apart x

omit [DecidableEq V] in
lemma size (s : Finset V) : #(c.lift s) = #s + #c.B := by
  rw [lift,card_union_of_disjoint (c.away s),card_map]

@[simp] lemma inverse (s : Finset V) : c.undo (c.lift s) = s := by
  ext x
  simp [undo,lift,c.apart]

lemma inject : Function.Injective c.lift := fun s t e => by
  simpa only [inverse] using congrArg c.undo e

@[simp] lemma mem {s : Finset V} : c.lift s ∈ c.push P ↔ s ∈ P :=
  ⟨fun ⟨_,h,e⟩ => c.inject e ▸ h,fun h => ⟨s,h,rfl⟩⟩

lemma drop (s : Finset V) (x : V) : (c.lift s).erase (c.e x) = c.lift (s.erase x) := by
  rw [lift,lift,erase_union_distrib,map_erase,erase_eq_of_notMem (c.apart x)]

omit [DecidableEq V] in
lemma seed {u : Finset W} (hu : u ∈ c.push P) : c.B ⊆ u := by
  obtain ⟨s,_,rfl⟩ := hu
  exact subset_union_right

def pull (a : Arrow W k) : Arrow V k where
  c s x := a.c (c.lift s) (c.e x)
  nz s x hx := a.nz _ _ (mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩))
  skew s x y hx hy hn := by
    have h := a.skew (c.lift s) (c.e x) (c.e y)
      (mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩))
      (mem_union_left _ (mem_map.mpr ⟨y,hy,rfl⟩)) (c.e.injective.ne hn)
    rwa [drop,drop] at h

lemma formula (a : Arrow W k) (g : Co W k) (s : Finset V)
    (h : ∀ y ∈ c.B, g ((c.lift s).erase y) = 0) :
    a.δ g (c.lift s) = (c.pull a).δ (g ∘ c.lift) s := by
  rw [Arrow.δ,show c.lift s = s.map c.e ∪ c.B from rfl,sum_union (c.away s),sum_map]
  simp only [lift] at h
  rw [sum_eq_zero (s:=c.B) (fun y hy => mul_eq_zero_of_right _ (h y hy)),add_zero]
  apply sum_congr rfl
  intro x _
  change a.c (c.lift s) (c.e x) * g ((c.lift s).erase (c.e x)) = _
  rw [drop]
  rfl

end Chart

end LerayColours

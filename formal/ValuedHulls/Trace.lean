import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Families on an arbitrary trace. Each consistent (d+1)-tuple must have a redundant position. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

namespace Trace

variable {I E : Type*} [Fintype I]

def Shared (U : I → Set E) (S : Finset I) : Set E := {x | ∀ i ∈ S, x ∈ U i}

def Redundant [DecidableEq I] (U : I → Set E) (d : ℕ) :=
  ∀ S : Finset I, #S = d+1 → (Shared U S).Nonempty →
    ∃ i ∈ S, Shared U (S.erase i) ⊆ U i

def Seen (U : I → Set E) (S : Finset I) :=
  univ.filter fun i => Shared U S ⊆ U i

def labels (U : I → Set E) (x : E) := univ.filter fun i => x ∈ U i

def bad (U : I → Set E) (d : ℕ) :=
  (powersetCard (d+1) univ).filter fun S => ¬(Shared U S).Nonempty

variable {U : I → Set E} {S : Finset I} {i j : I} {d : ℕ}

@[simp] lemma mem_bad : S ∈ bad U d ↔ #S = d+1 ∧ ¬(Shared U S).Nonempty := by
  simp [bad,mem_powersetCard]

@[simp] lemma mem_Seen : i ∈ Seen U S ↔ Shared U S ⊆ U i := by
  simp [Seen]

lemma inside (U : I → Set E) (S : Finset I) : S ⊆ Seen U S :=
  fun _ hj => mem_Seen.mpr fun _ h => h _ hj

lemma bounded (h : (Shared U S).Nonempty) {r : ℕ} (hr : ∀ x, #(labels U x) ≤ r) :
    #(Seen U S) ≤ r := by
  obtain ⟨x,hx⟩ := h
  exact (card_le_card (show Seen U S ⊆ labels U x from
    fun i hi => mem_filter.mpr ⟨mem_univ _,mem_Seen.mp hi hx⟩)).trans (hr x)

lemma increases [DecidableEq I] (he : Shared U (S.erase i) ⊆ U i) (hj : j ∉ Seen U S) :
    #(Seen U S) < #(Seen U (insert j (S.erase i))) := by
  have ht : Shared U (insert j (S.erase i)) ⊆ Shared U S := by
    intro x hx
    have h : x ∈ Shared U (S.erase i) := fun k hk => hx k (mem_insert_of_mem hk)
    intro k hk
    by_cases e : k = i
    · exact e.symm ▸ he h
    exact h k (mem_erase.mpr ⟨e,hk⟩)
  apply card_lt_card
  exact ⟨fun k hk => mem_Seen.mpr (ht.trans (mem_Seen.mp hk)),
    fun h => hj (h (inside _ _ (mem_insert_self _ _)))⟩

end Trace

end ValuedHulls

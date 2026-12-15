import ToleranceTrees.Collapse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! A critical family with transversal number t + 1, indexed by its edges. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V α : Type} [DecidableEq V]

def Hits (D A : Finset V) := ∃ x ∈ A, x ∈ D

def Covers (I : Finset α) (E : α → Finset V) (D : Finset V) :=
  ∀ i ∈ I, Hits D (E i)

def Witness (t : ℕ) (I : Finset α) (E : α → Finset V) (i : α) (D : Finset V) :=
  #D ≤ t ∧ Disjoint D (E i) ∧ ∀ j ∈ I, j ≠ i → Hits D (E j)

def Tight (t : ℕ) (I : Finset α) (E : α → Finset V) :=
  ∀ i ∈ I, ∃ D, Witness t I E i D

def Critical (t : ℕ) (I : Finset α) (E : α → Finset V) :=
  Tight t I E ∧ ∀ D, #D ≤ t → ¬Covers I E D

variable {I : Finset α} {E : α → Finset V} {D : Finset V} {i : α} {t : ℕ}

omit [DecidableEq V] in
lemma missed {A : Finset V} : ¬Hits D A ↔ Disjoint D A :=
  ⟨fun e => disjoint_left.mpr fun x hx hy => e ⟨x,hy,hx⟩,
    fun h ⟨_,hx,hy⟩ => disjoint_left.mp h hy hx⟩

omit [DecidableEq V] in
lemma not_cover (h : Critical t I E) (hd : #D ≤ t) :
    ∃ i ∈ I, Disjoint D (E i) := by
  have hn := h.2 D hd
  unfold Covers at hn
  push Not at hn
  simpa only [missed] using hn

lemma saturation (h : Critical t I E) (hi : (E i).Nonempty) (hw : Witness t I E i D) :
    D ⊆ I.biUnion E := by
  intro y hy
  by_contra hn
  obtain ⟨x,hx⟩ := hi
  apply h.2 (insert x (D.erase y))
  · have hm := card_insert_le x (D.erase y)
    rw [card_erase_of_mem hy] at hm
    have ht := card_pos.mpr (show D.Nonempty from ⟨y,hy⟩)
    have hh := hw.1
    omega
  intro j hj
  by_cases e : j = i
  · subst j
    exact ⟨x,hx,mem_insert_self _ _⟩
  obtain ⟨z,hz,hz'⟩ := hw.2.2 j hj e
  exact ⟨z,hz,mem_insert_of_mem (mem_erase.mpr ⟨fun e =>
    hn (mem_biUnion.mpr ⟨j,hj,e ▸ hz⟩),hz'⟩)⟩

end ToleranceClocks

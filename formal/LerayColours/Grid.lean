import LerayColours.Copy
import LerayColours.Intersection
import Mathlib.Data.Fintype.Sum

/-! A square of copies of the marked labels. The diagonal keeps the original label names. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

abbrev Grid (V : Type*) := V ⊕ (V × V)

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]
  {K : Family V} {T X S : Finset V} {i j : V} {r u : Finset (Grid V)}

def original : V ↪ Grid V := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
def extra : (V × V) ↪ Grid V := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩

def marks (T : Finset V) := ((T ×ˢ T).filter (fun p => p.1 ≠ p.2)).map extra

@[simp] lemma original_free (i : V) : Sum.inl i ∉ marks T := by
  simp [marks,extra]

@[simp] lemma extra_iff :
    (Sum.inr (i,j) : Grid V) ∈ marks T ↔ (i ∈ T ∧ j ∈ T) ∧ i ≠ j := by
  simp [marks,extra]

def panel (T : Finset V) : Chart V (Grid V) :=
  ⟨original,marks T,fun _ => original_free _⟩

def cell (T : Finset V) (i x : V) : Grid V :=
  if x ∈ T ∧ x ≠ i then Sum.inr (i,x) else Sum.inl x

def row (T : Finset V) (i : V) : Chart V (Grid V) where
  e := ⟨cell T i,by
    intro x y h
    unfold cell at h
    split at h <;> split at h <;> simp_all⟩
  B := ∅
  apart _ := notMem_empty _

@[simp] lemma pick : j ∈ (panel T).undo r ↔ Sum.inl j ∈ r := mem_preimage
@[simp] lemma readCell : j ∈ (row T i).undo r ↔ cell T i j ∈ r := mem_preimage

@[simp] lemma inOld : Sum.inl j ∈ (panel T).lift S ↔ j ∈ S := by
  change _ ∈ S.map original ∪ marks T ↔ _
  simp [original]

@[simp] lemma inNew :
    Sum.inr (i,j) ∈ (panel T).lift S ↔ (i ∈ T ∧ j ∈ T) ∧ i ≠ j := by
  change _ ∈ S.map original ∪ marks T ↔ _
  simp [original]

lemma marks_card (T : Finset V) : #(panel T).B + #T = #T * #T := by
  let D := fun p : V × V => p.1 ≠ p.2
  have he : (T ×ˢ T).filter (fun p => ¬ D p) =
      T.map (⟨fun x => (x,x),fun _ _ h => congrArg Prod.fst h⟩ : V ↪ V × V) := by
    ext ⟨i,j⟩
    simp [D]
    grind
  have h := card_filter_add_card_filter_not (s:=T ×ˢ T) D
  rw [he,card_map,card_product] at h
  change #(marks T) + _ = _
  rw [marks,card_map]
  exact h

def high (T : Finset V) (r : Finset (Grid V)) := (panel T).undo r ∪ T

lemma high_mono (T : Finset V) : Monotone (high T) :=
  fun _ _ h => union_subset_union ((panel T).sub h) Subset.rfl

lemma row_subset : (row T i).undo r ⊆ high T r := by
  intro j hj
  by_cases ht : j ∈ T
  · exact mem_union_right _ ht
  exact mem_union_left _ (by simpa [cell,ht] using hj)

end LerayColours

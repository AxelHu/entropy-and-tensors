import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-! Elementary collapses and ordered removal of pieces, including the empty free face. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

abbrev Family (V : Type*) := Finset (Finset V)

variable {V : Type*} [DecidableEq V]

def Closed (K : Family V) := ∀ ⦃s t⦄, s ⊆ t → t ∈ K → s ∈ K

def cut (K : Family V) (a : Finset V) := K.filter (fun s => ¬a ⊆ s)

def Free (K : Family V) (a b : Finset V) :=
  a ⊆ b ∧ b ∈ K ∧ ∀ s ∈ K, a ⊆ s → s ⊆ b

inductive Collapses (d : ℕ) : Family V → Prop where
  | empty : Collapses d ∅
  | step {K : Family V} {a b : Finset V} (size : #a ≤ d) (free : Free K a b)
      (rest : Collapses d (cut K a)) : Collapses d K

variable {K L : Family V} {d : ℕ} {a b : Finset V}

lemma Closed.cut (h : Closed K) (a : Finset V) : Closed (cut K a) := by
  intro S T hs ht
  obtain ⟨ht',hn⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨h hs ht',fun e => hn (e.trans hs)⟩

/-- A set of stages that can be removed independently of all later faces.
The piece need not itself be closed under taking subfaces. -/
def Piece (d : ℕ) (K : Family V) :=
  ∀ L : Family V, (∀ s ∈ K, ∀ u ∈ L, ¬s ⊆ u) → Collapses d L → Collapses d (K ∪ L)

lemma Piece.empty : Piece (V:=V) d ∅ := by
  intro L _ h
  simpa using h

lemma Piece.join (hk : Piece d K) (hl : Piece d L)
    (sep : ∀ s ∈ K, ∀ u ∈ L, ¬s ⊆ u) : Piece d (K ∪ L) := by
  intro M h hm
  rw [union_assoc]
  refine hk _ ?_ (hl M (fun s hs => h s (mem_union_right _ hs)) hm)
  intro s hs u hu
  rcases mem_union.mp hu with hu | hu
  · exact sep s hs u hu
  exact h s (mem_union_left _ hs) u hu

lemma Piece.ends (hk : Piece d K) : Collapses d K := by
  simpa using hk ∅ (by simp) .empty

lemma Piece.interval (ha : #a ≤ d) (he : ∀ s, s ∈ K ↔ a ⊆ s ∧ s ⊆ b) :
    Piece d K := by
  by_cases hab : a ⊆ b
  · intro L h hl
    have hx (s : Finset V) (hs : s ∈ L) : ¬a ⊆ s :=
      h a ((he a).mpr ⟨Subset.rfl,hab⟩) s hs
    have hf : Free (K ∪ L) a b := by
      refine ⟨hab,mem_union_left _ ((he b).mpr ⟨hab,Subset.rfl⟩),?_⟩
      intro s hs h'
      exact ((he s).mp ((mem_union.mp hs).resolve_right fun e => hx s e h')).2
    apply Collapses.step ha hf
    have hc : cut (K ∪ L) a = L := by
      ext s
      simp only [cut,mem_filter,mem_union,he]
      exact ⟨fun h => h.1.resolve_left (fun h' => h.2 h'.1),
        fun h => ⟨.inr h,hx s h⟩⟩
    rwa [hc]
  have hk : K = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs =>
    hab (((he s).mp hs).1.trans ((he s).mp hs).2)
  rw [hk]
  exact .empty

end ToleranceTrees

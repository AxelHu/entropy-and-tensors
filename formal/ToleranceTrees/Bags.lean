import ToleranceTrees.Scan

/-! From elementary one-collapses to a running-intersection family of bags, without graph-theoretic assumptions. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V]

inductive Tree : Family V → Prop where
  | empty : Tree ∅
  | single (x : Finset V) : Tree {x}
  | add {P : Family V} {x p : Finset V} (h : Tree P)
      (hp : p ∈ P) (hx : Link x p P) : Tree (insert x P)

def nerve (P : Family V) := P.biUnion Finset.powerset

@[simp] lemma mem_nerve {P : Family V} {S : Finset V} :
    S ∈ nerve P ↔ ∃ x ∈ P, S ⊆ x := by simp [nerve]

variable {P K : Family V} {x p : Finset V}

lemma Tree.rooted (h : Tree P) : Rooted P := by
  induction h with
  | empty => simp [Rooted]
  | single => exact .single _
  | add _ hp hx ih => exact ih.add hp hx

lemma Tree.extend (hk : Closed K) {v : V}
    (hf : Free K {v} x) (hP : Tree P) (he : cut K {v} = nerve P) :
    Tree (insert x P) ∧ K = nerve (insert x P) := by
  have hl (S) : S ∈ nerve P ↔ S ∈ K ∧ v ∉ S := by
    rw [← he]
    simp [cut]
  have hp : x.erase v ∈ nerve P := (hl _).mpr ⟨hk (erase_subset _ _) hf.2.1,notMem_erase _ _⟩
  obtain ⟨y,hy,hs⟩ := mem_nerve.mp hp
  constructor
  · apply hP.add hy
    intro z hz i hi
    have h' := ((hl z).mp (mem_nerve.mpr ⟨z,hz,Subset.rfl⟩)).2
    obtain ⟨hi,hz'⟩ := mem_inter.mp hi
    exact hs (mem_erase.mpr ⟨fun e => h' (e ▸ hz'),hi⟩)
  ext S
  rw [mem_nerve]
  constructor
  · intro hS
    by_cases h : v ∈ S
    · exact ⟨x,mem_insert_self _ _,hf.2.2 S hS (singleton_subset_iff.mpr h)⟩
    obtain ⟨y,hy,hs⟩ := mem_nerve.mp ((hl S).mpr ⟨hS,h⟩)
    exact ⟨y,mem_insert_of_mem hy,hs⟩
  rintro ⟨z,hz,hsub⟩
  rcases mem_insert.mp hz with rfl | hz
  · exact hk hsub hf.2.1
  exact ((hl S).mp (mem_nerve.mpr ⟨z,hz,hsub⟩)).1

theorem one_bags (h : Collapses 1 K) (hk : Closed K) :
    ∃ P, Tree P ∧ K = nerve P := by
  induction h with
  | empty => exact ⟨∅,.empty,by simp [nerve]⟩
  | @step K a b ha hf _ ih =>
    rcases Nat.eq_or_lt_of_le ha with he | he
    · obtain ⟨v,rfl⟩ := card_eq_one.mp he
      obtain ⟨P,hP,h'⟩ := ih (hk.cut _)
      exact ⟨_,Tree.extend hk hf hP h'⟩
    have ha' := card_eq_zero.mp (show #a = 0 by omega)
    subst a
    refine ⟨{b},.single _,?_⟩
    ext S
    simp only [mem_nerve,mem_singleton,exists_eq_left]
    exact ⟨fun hs => hf.2.2 S hs (empty_subset _),fun hs => hk hs hf.2.1⟩

end ToleranceTrees

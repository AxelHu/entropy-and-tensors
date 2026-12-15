import TolerancePairs.Sector
import TolerancePairs.Centre

/-! A face with one outside label has only the central deletion alternatives. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {K : Family V}
  {A B D S : Finset V} {x : V}

def outer (K : Family V) (A B D : Finset V) (x : V) :=
  sector (insert x A) (B \ A) (centre (link K x) A D)

lemma mask (ha : A ⊆ B) (hx : x ∉ B) :
    (insert x A ⊆ S ∧ S \ insert x A ⊆ B \ A) ↔ A ⊆ S ∧ S \ B = {x} := by
  constructor
  · rintro ⟨ht,hs⟩
    obtain ⟨he,hh⟩ := insert_subset_iff.mp ht
    refine ⟨hh,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨he,hx⟩))⟩
    intro i hi
    obtain ⟨h,h'⟩ := mem_sdiff.mp hi
    by_cases e : i = x
    · exact mem_singleton.mpr e
    exact (h' (mem_sdiff.mp (hs (mem_sdiff.mpr
      ⟨h,fun z => (mem_insert.mp z).elim e (fun v => h' (ha v))⟩))).1).elim
  rintro ⟨ht,hs⟩
  have hh : x ∈ S \ B := by rw [hs]; simp
  refine ⟨insert_subset (mem_sdiff.mp hh).1 ht,?_⟩
  intro i hi
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨?_,fun e => h' (mem_insert_of_mem e)⟩
  by_contra e
  have he : i ∈ S \ B := mem_sdiff.mpr ⟨h,e⟩
  rw [hs] at he
  exact h' (mem_insert.mpr (.inl (mem_singleton.mp he)))

lemma unpack (ht : A ⊆ S) (hs : x ∈ S) (hx : x ∉ A) {i : V} (hi : i ∈ A) :
    insert x (A.erase i ∪ (S \ insert x A)) = S.erase i := by
  ext j
  have hne : x ≠ i := fun e => hx (e.symm ▸ hi)
  simp only [mem_insert,mem_union,mem_erase,mem_sdiff]
  grind

lemma mem_outer (ha : A ⊆ B) (hx : x ∉ B) :
    S ∈ outer K A B D x ↔ (A ⊆ S ∧ S \ B = {x}) ∧
      ∀ i ∈ A, i ∈ D → S.erase i ∉ K := by
  rw [outer,mem_sector,← and_assoc,mask ha hx]
  apply and_congr_right
  intro h
  have he : x ∈ S \ B := by rw [h.2]; simp
  have ht := (mem_sdiff.mp he).1
  have hn : x ∉ A := fun e => hx (ha e)
  simp only [centre,mem_link,not_exists,not_and]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [unpack h.1 ht hn hi]

lemma unique_outer (ha : A ⊆ B) (hx : x ∉ B)
    (h : S ∈ outer K A B D x) : S \ B = {x} :=
  ((mem_outer ha hx).mp h).1.2

end TolerancePairs

import TolerancePairs.Grouping
import TolerancePairs.Allowed

/-! Characterization of the newly added faces in a lifted elementary collapse. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {K : Family V}
  {A B D S : Finset V} {x : V}

lemma alternative (ha : A ⊆ S) :
    S ∈ allow D (cut K A) ↔ ∃ i ∈ A, i ∈ D ∧ S.erase i ∈ K := by
  rw [mem_allow]
  simp only [cut,mem_filter,ha,not_true_eq_false,and_false,false_or]
  constructor
  · rintro ⟨i,_,hd,hk,h⟩
    exact ⟨i,by_contra fun e => h (subset_erase.mpr ⟨ha,e⟩),hd,hk⟩
  rintro ⟨i,hi,hd,h⟩
  exact ⟨i,ha hi,hd,h,fun e => (mem_erase.mp (e hi)).1 rfl⟩

lemma forward (hk : Closed K) (hf : Free K A B)
    (hs : S ∈ allow D K) (hn : S ∉ allow D (cut K A)) :
    S ∈ (D \ B).biUnion (outer K A B D) ∪ inner A B D := by
  have h : A ⊆ S := by
    by_contra e
    apply hn
    rw [mem_allow] at hs ⊢
    rcases hs with h|⟨i,hi,hd,h⟩
    · exact .inl (mem_filter.mpr ⟨h,e⟩)
    exact .inr ⟨i,hi,hd,mem_filter.mpr ⟨h,fun t => e (t.trans (erase_subset _ _))⟩⟩
  rw [alternative h] at hn
  by_cases e : S ⊆ B
  · refine mem_union_right _ (mem_inner.mpr ⟨e,h,disjoint_left.mpr ?_⟩)
    intro i hi hd
    exact hn ⟨i,hi,hd,hk ((erase_subset _ _).trans e) hf.2.1⟩
  obtain ⟨i,hi,hd,hk⟩ := (mem_allow.mp hs).resolve_left (fun hs' => e (hf.2.2 _ hs' h))
  have hi' : i ∉ A := fun t => hn ⟨i,t,hd,hk⟩
  have ht := hf.2.2 _ hk (subset_erase.mpr ⟨h,hi'⟩)
  have hn' : i ∉ B := fun e' => e (by simpa [hi] using insert_subset e' ht)
  refine mem_union_left _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hd,hn'⟩,
    (mem_outer hf.1 hn').mpr ⟨⟨h,?_⟩,fun j hj hd' he' => hn ⟨j,hj,hd',he'⟩⟩⟩)
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hi,hn'⟩))
  intro j hj
  obtain ⟨hj',hj''⟩ := mem_sdiff.mp hj
  exact mem_singleton.mpr (by_contra fun t => hj'' (ht (mem_erase.mpr ⟨t,hj'⟩)))

theorem fresh (hk : Closed K) (hf : Free K A B) :
    allow D K \ allow D (cut K A) =
      (D \ B).biUnion (outer K A B D) ∪ inner A B D := by
  ext S
  rw [mem_sdiff]
  constructor
  · exact fun h => forward hk hf h.1 h.2
  intro h
  rcases mem_union.mp h with h|h
  · obtain ⟨x,hx,he⟩ := mem_biUnion.mp h
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hx
    obtain ⟨⟨ha,hs⟩,hw⟩ := (mem_outer hf.1 hn).mp he
    have hi : x ∈ S \ B := by rw [hs];simp
    have ht : S.erase x ⊆ B := by
      intro i hi
      by_contra e
      have hi' : i ∈ S \ B := mem_sdiff.mpr ⟨mem_of_mem_erase hi,e⟩
      rw [hs] at hi'
      exact (mem_erase.mp hi).1 (mem_singleton.mp hi')
    rw [alternative ha]
    refine ⟨mem_allow.mpr (.inr ⟨x,(mem_sdiff.mp hi).1,hd,hk ht hf.2.1⟩),?_⟩
    rintro ⟨i,hi,hD,hK⟩
    exact hw i hi hD hK
  obtain ⟨hs,ha,hd⟩ := mem_inner.mp h
  rw [alternative ha]
  refine ⟨mem_allow.mpr (.inl (hk hs hf.2.1)),?_⟩
  rintro ⟨i,hi,hD,_⟩
  exact disjoint_left.mp hd hi hD

end TolerancePairs

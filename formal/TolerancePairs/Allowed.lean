import ToleranceTrees.Tolerance

/-! One deletion among an arbitrary set of authorized labels. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V]

def allow (D : Finset V) (K : Family V) :=
  univ.filter fun S => S ∈ K ∨ ∃ i ∈ S, i ∈ D ∧ S.erase i ∈ K

variable {K : Family V} {D S T : Finset V}

@[simp] lemma mem_allow :
    S ∈ allow D K ↔ S ∈ K ∨ ∃ i ∈ S, i ∈ D ∧ S.erase i ∈ K := by simp [allow]

lemma allow_closed (hk : Closed K) : Closed (allow D K) := by
  intro S T hs ht
  rw [mem_allow] at ht ⊢
  rcases ht with h | ⟨i,_,hi,h⟩
  · exact .inl (hk hs h)
  by_cases e : i ∈ S
  · exact .inr ⟨i,e,hi,hk (erase_subset_erase _ hs) h⟩
  exact .inl (hk (subset_erase.mpr ⟨hs,e⟩) h)

lemma tolerance_eq (hk : Closed K) : tolerance 1 K = allow univ K := by
  ext S
  rw [mem_tolerance,mem_allow]
  constructor
  · rintro ⟨T,ht,hs,h⟩
    rcases eq_empty_or_nonempty (S \ T) with he | ⟨i,hi⟩
    · exact .inl (hk (sdiff_eq_empty_iff_subset.mp he) ht)
    refine .inr ⟨i,(mem_sdiff.mp hi).1,mem_univ _,hk ?_ ht⟩
    intro j hj
    by_contra hn
    exact (mem_erase.mp hj).1 (card_le_one.mp h j
      (mem_sdiff.mpr ⟨mem_of_mem_erase hj,hn⟩) i hi)
  rintro (e|⟨i,hi,_,h⟩)
  · exact ⟨S,e,Subset.rfl,by simp⟩
  exact ⟨_,h,erase_subset _ _,by
    rw [card_sdiff_of_subset (erase_subset i S),card_erase_of_mem hi]
    omega⟩

end TolerancePairs

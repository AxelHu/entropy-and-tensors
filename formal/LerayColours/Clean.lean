import LerayColours.Tests

/-! A missing cell certifies a failed deletion. Hence the clean layers are exactly shifted copies. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]
  {K : Family V} {T X S : Finset V} {i j : V} {r u : Finset (Grid V)}

lemma required (h : Lower K) (hr : r ∈ core K T X) (hi : i ∈ T) (hj : j ∈ T) :
    cell T i j ∈ r := by
  by_contra he
  apply hr.1.1 i hi
  have hn : j ∉ (row T i).undo r := mt readCell.mp he
  apply h _ (hr.2 j hj)
  intro x hx
  exact mem_erase.mpr ⟨by rintro rfl; contradiction,row_subset hx⟩

lemma diag_sub (h : Lower K) (hr : r ∈ core K T X) : r ∈ diagonal K T X := by
  refine ⟨hr.1,?_⟩
  rintro (_|⟨i,j⟩) hm
  · exact (original_free _ hm).elim
  obtain ⟨⟨hi,hj⟩,hn⟩ := extra_iff.mp hm
  simpa [cell,hj,Ne.symm hn] using required h hr hi hj

lemma full_row (hr : marks T ⊆ r) (hi : i ∈ T) :
    (high T r).erase i ⊆ (row T i).undo r := by
  intro j hj
  obtain ⟨hn,hh⟩ := mem_erase.mp hj
  rw [readCell]
  by_cases ht : j ∈ T
  · rw [cell,if_pos ⟨ht,hn⟩]
    exact hr (extra_iff.mpr ⟨⟨hi,ht⟩,hn.symm⟩)
  simpa [cell,ht] using (mem_union.mp hh).resolve_right ht

lemma row_lift (hi : i ∈ T) (hS : T ⊆ S) : (row T i).undo ((panel T).lift S) = S := by
  ext x
  rw [readCell,cell]
  split
  next h =>
    simp [hi,h.1,Ne.symm h.2,hS h.1]
  exact inOld

lemma all_old (h : marks T ⊆ r) (hx : r ∈ box ((panel T).lift X)) :
    (panel T).lift ((panel T).undo r) = r := by
  ext y
  rcases y with j|⟨i,j⟩
  · simp
  rw [inNew,← extra_iff]
  exact ⟨fun he => h he,fun he => extra_iff.mpr (inNew.mp (hx he))⟩

theorem core_eq (h : Lower K) (ht : T.Nonempty) (X : Finset V) :
    core K T X = (panel T).push (marked K T X) := by
  ext r
  constructor
  · intro hr
    have hm : T ⊆ (panel T).undo r := by
      intro i hi
      rw [pick]
      simpa [cell] using required h hr hi hi
    have e : high T r = (panel T).undo r := union_eq_left.mpr hm
    obtain ⟨i,hi⟩ := ht
    have hn : high T r ∉ K := fun he => hr.1.1 i hi (h row_subset he)
    have hc : high T r ∈ clears K T := hr.2
    rw [e] at hn hc
    exact ⟨_,⟨⟨hn,fun _ hy => inOld.mp (hr.1.2 (pick.mp hy))⟩,hc⟩,
      all_old (diag_sub h hr).2 hr.1.2⟩
  rintro ⟨s,hs,rfl⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    change (row T i).undo ((panel T).lift s) ∉ K
    rw [row_lift hi (active hs)]
    exact hs.1.1
  · exact union_subset_union (map_subset_map.mpr hs.1.2) Subset.rfl
  change high T ((panel T).lift s) ∈ clears K T
  rw [high,Chart.inverse,union_eq_left.mpr (active hs)]
  exact hs.2

#print axioms core_eq

end LerayColours

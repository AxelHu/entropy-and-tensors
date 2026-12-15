import TolerancePairs.Arms

/-! A six-label witness. Even if only the two central labels may be deleted the cost is five. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

def star := exampleK (0 : Fin 6) 1 2 3 4 5

lemma no_full (D : Finset (Fin 6)) : univ ∉ allow D star := by
  rw [mem_allow]
  rintro (h|⟨i,_,_,h⟩)
  · simp [star] at h
  simp [star] at h
  grind

lemma proper_face {S : Finset (Fin 6)} {D : Finset (Fin 6)}
    (hd : ({0,1} : Finset (Fin 6)) ⊆ D)
    (hs : #S ≤ 5) : S ∈ allow D star := by
  have go (i : Fin 6) (hi : i ∈ D) (he : S.erase i ∈ star) : S ∈ allow D star := by
    rw [mem_allow]
    by_cases h : i ∈ S
    · exact .inr ⟨i,h,hi,he⟩
    rw [erase_eq_of_notMem h] at he
    exact .inl he
  obtain ⟨i,_,hi⟩ := not_subset.mp (show ¬(univ : Finset (Fin 6)) ⊆ S from by
    intro h
    have t := (card_le_card h).trans hs
    simp at t)
  by_cases h : (0 : Fin 6) ∉ S ∨ (2 : Fin 6) ∉ S ∨ (3 : Fin 6) ∉ S
  · apply go 1 (hd (by simp))
    simp [star]
    tauto
  apply go 0 (hd (by simp))
  simp [star]
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  grind

theorem sharp_restricted (D : Finset (Fin 6)) (hd : ({0,1} : Finset (Fin 6)) ⊆ D) :
    ¬Collapses 4 (allow D star) :=
  no_start (no_full D) (fun _ hs => proper_face hd hs)

theorem sharp :
    ∃ K : Family (Fin 6), Closed K ∧ Collapses 2 K ∧ ¬Collapses 4 (tolerance 1 K) := by
  have hc : Closed star := example_closed _ _ _ _ _ _
  exact ⟨star,hc,example_two _ _ _ _ _ _,
    (tolerance_eq hc).symm ▸ sharp_restricted univ (subset_univ _)⟩

#print axioms sharp

end TolerancePairs

import LerayColours.Clean

/-! Within each fixed set of ordinary labels, a failed deletion supplies a pivot. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]
  {K : Family V} {T X S : Finset V} {i j : V} {r u : Finset (Grid V)}

lemma raise (hi : i ∈ T) (r : Finset (Grid V)) :
    high T (insert (Sum.inl i) r) = high T r := by
  ext x
  by_cases he : x = i
  · simp [high,he,hi]
  simp [high,he]

lemma stays (hi : i ∈ T) (hj : j ≠ i) (r : Finset (Grid V)) :
    (row T j).undo (insert (Sum.inl i) r) = (row T j).undo r := by
  ext x
  have hn : cell T j x ≠ Sum.inl i := by
    by_cases he : x = i
    · simp [cell,he,hi,Ne.symm hj]
    unfold cell
    split
    · exact Sum.inr_ne_inl
    exact fun e => he (Sum.inl.inj e)
  simp [hn]

lemma toggle_diag (h : Lower K) (ht : T ⊆ X) (hi : i ∈ T)
    (he : (high T r).erase i ∉ K) :
    insert (Sum.inl i) r ∈ diagonal K T X ↔ r ∈ diagonal K T X := by
  constructor
  · intro hu
    have hm : marks T ⊆ r := by
      intro y hy
      exact (mem_insert.mp (hu.2 hy)).resolve_left (fun e => original_free i (e ▸ hy))
    refine ⟨⟨?_,Subset.trans (subset_insert _ _) hu.1.2⟩,hm⟩
    intro j hj
    by_cases hn : j = i
    · subst j
      exact fun e => he (h (full_row hm hi) e)
    have hh : (row T j).undo (insert (Sum.inl i) r) ∉ K := hu.1.1 j hj
    rw [stays hi hn] at hh
    exact hh
  intro hr
  refine ⟨⟨?_,insert_subset_iff.mpr ⟨inOld.mpr (ht hi),hr.1.2⟩⟩,hr.2.trans (subset_insert _ _)⟩
  intro j hj
  exact (row T j).upper h.dual (subset_insert _ _) (hr.1.1 j hj)

lemma bad_acyclic (h : Lower K) (ht : T ⊆ X) (S : Finset V)
    (a : Arrow (Grid V) k) (n : ℕ) :
    Van a {r | r ∈ diagonal K T X \ core K T X ∧ high T r = S} n := by
  let P : Family (Grid V) := {r | r ∈ diagonal K T X ∧ high T r = S}
  by_cases hc : S ∈ clears K T
  · apply (show {r | r ∈ diagonal K T X \ core K T X ∧ high T r = S} = ∅ from ?_).symm ▸
      Van.zero a n
    exact Set.eq_empty_of_forall_notMem fun r hr =>
      hr.1.2 ⟨hr.1.1.1,show high T r ∈ clears K T by rwa [hr.2]⟩
  have hp : {r | r ∈ diagonal K T X \ core K T X ∧ high T r = S} = P := by
    ext r
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,fun hr =>
      hc (by rw [←e.2]; exact hr.2)⟩,e.2⟩⟩
  rw [hp]
  have hm : Middle P := by
    intro r s t e e' hr ht'
    exact ⟨h.diag T X e e' hr.1 ht'.1,le_antisymm
      ((high_mono T e').trans_eq ht'.2) (hr.2.symm.trans_le (high_mono T e))⟩
  change ¬ ∀ i ∈ T, S.erase i ∈ K at hc
  push Not at hc
  obtain ⟨i,hi,hn⟩ := hc
  apply Toggle.van hm (x:=Sum.inl i)
  intro r
  by_cases he : high T r = S
  · rw [←he] at hn
    simp only [P,Set.mem_setOf_eq,raise hi,toggle_diag h ht hi hn]
  simp [P,raise hi,he]

end LerayColours

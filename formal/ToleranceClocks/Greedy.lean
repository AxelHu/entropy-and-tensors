import ToleranceClocks.Selection

/-! Select the smallest score among deletions that hit all previously selected bases. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V]
  {c : Clock V} {t : ℕ} {S : Finset V} {C : Family V} {I : Finset ℕ}

lemma search (h : Listable c t S I)
    (hc : ∀ D, D ∈ C ↔ #D ≤ t ∧ Covers I c.lo D)
    (hl : ∀ D ∈ C, ∀ i ∈ I, i < c.score (S \ D)) :
    ∃ J, Winners c t S J := by
  induction C using Finset.strongInductionOn generalizing I with
  | _ C ih =>
    rcases eq_empty_or_nonempty C with rfl|hn
    · exact ⟨I,h,fun D hd he => notMem_empty _ ((hc D).mpr ⟨hd,he⟩)⟩
    obtain ⟨D,hd,hm⟩ := exists_min_image C (fun E => c.score (S \ E)) hn
    let j := c.score (S \ D)
    obtain ⟨h1,h2⟩ := (hc _).mp hd
    have ls := choose_next h (show c.score (S \ D) = j from rfl) h1 h2 (hl _ hd)
    let C' := C.filter fun E => Hits E (c.lo j)
    have hs : C' ⊂ C := by
      refine ⟨filter_subset _ _,?_⟩
      intro he
      exact missed.mpr (own (show c.score (S \ D) = j from rfl)) (mem_filter.mp (he hd)).2
    refine ih C' hs ls ?_ ?_
    · intro E
      rw [show C' = C.filter (fun E => Hits E (c.lo j)) from rfl,mem_filter,hc]
      simp only [Covers,forall_mem_insert]
      tauto
    intro E he i hi
    obtain ⟨ht,hx⟩ := mem_filter.mp he
    rcases mem_insert.mp hi with rfl|hi'
    · apply lt_of_le_of_ne (hm E ht)
      intro e
      exact missed.mpr (own e.symm) hx
    exact hl E ht i hi'

theorem select [Fintype V] (c : Clock V) (t : ℕ) (S : Finset V) :
    ∃ I, Winners c t S I := by
  refine search (I:=∅) (C:=univ.filter fun D : Finset V => #D ≤ t) ?_ ?_ ?_
  · simp [Listable]
  · simp [Covers]
  simp

#print axioms select

end ToleranceClocks

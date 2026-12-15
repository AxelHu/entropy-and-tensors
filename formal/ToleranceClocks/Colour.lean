import ToleranceClocks.Neighbours

/-! One common face contains every label outside at most d colours. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
  {K : Family V} {d : ℕ}

def rainbow (χ : V → I) (S : Finset V) := ∀ i ∈ S, ∀ j ∈ S, χ i = χ j → i = j

omit [Fintype V] in
lemma rainbow_more {χ : V → I} {S : Finset V} {x : V}
    (hs : rainbow χ S) (hx : χ x ∉ S.image χ) : rainbow χ (insert x S) := by
  intro i hi j hj e
  rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hj with hj|hj
  · exact hi.trans hj.symm
  · subst i
    exact (hx (mem_image.mpr ⟨_,hj,e.symm⟩)).elim
  · subst j
    exact (hx (mem_image.mpr ⟨_,hi,e⟩)).elim
  exact hs _ hi _ hj e

theorem colour (hk : Presented K d) (χ : V → I)
    (h : ∀ S, rainbow χ S → #S ≤ d+1 → S ∈ K) :
    ∃ C : Finset I, #C ≤ d ∧ {x ∈ (univ : Finset V) | χ x ∉ C} ∈ K := by
  let M := univ.filter (rainbow χ)
  have hm : Closed M := by
    intro S T hs ht
    exact mem_filter.mpr ⟨mem_univ _,fun i hi j hj =>
      (mem_filter.mp ht).2 i (hs hi) j (hs hj)⟩
  have hn : M.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [rainbow]⟩⟩
  have ht : Local M K d := fun S hs => h S (mem_filter.mp hs).2
  obtain ⟨B,hb,hb',T,ht,_,he⟩ := neighbours hk hm hn ht
  obtain ⟨_,hh⟩ := hk
  refine ⟨B.image χ,card_image_le.trans hb',hh.closed ?_ ht⟩
  intro x hx
  refine he x (mem_filter.mpr ⟨mem_univ _,?_⟩)
  exact rainbow_more (mem_filter.mp hb).2 (mem_filter.mp hx).2

#print axioms colour

end ToleranceClocks

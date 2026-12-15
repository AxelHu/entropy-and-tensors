import ToleranceClocks.Clock

/-! Compress any totally ordered score type into a finite clock. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [Fintype V] {α : Type*} [LinearOrder α]
  {K : Family V} {d : ℕ}

def index (g : Finset V → α) (S : Finset V) :=
  #((univ : Family V).filter fun T => g T < g S)

lemma index_strict (g : Finset V → α) {S T : Finset V} (h : g S < g T) :
    index g S < index g T := by
  apply card_lt_card
  refine ⟨fun U hu => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hu).2).trans h⟩,?_⟩
  intro he
  exact (lt_irrefl _) (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ S,h⟩))).2

lemma index_eq (g : Finset V → α) (S T : Finset V) :
    index g S = index g T ↔ g S = g T := by
  refine ⟨fun e => le_antisymm ?_ ?_,fun h => by simp only [index,h]⟩
  · exact le_of_not_gt fun h => (index_strict g h).ne e.symm
  exact le_of_not_gt fun h => (index_strict g h).ne e

theorem build (hk : Closed K) (g : Finset V → α) (hg : Monotone g)
    (hs : ∀ S ∈ K, ∀ T, g T = g S → T ∈ K)
    (hp : ∀ S, ∃ A B : Finset V, (∀ T, g T = g S ↔ A ⊆ T ∧ T ⊆ B) ∧
      (S ∈ K → #A ≤ d) ∧ #A ≤ d+1) : Presented K d := by
  have h (i : ℕ) : ∃ A B : Finset V, ∀ S, index g S = i →
      (∀ T, index g T = i ↔ A ⊆ T ∧ T ⊆ B) ∧
      (S ∈ K → #A ≤ d) ∧ #A ≤ d+1 := by
    by_cases e : ∃ S, index g S = i
    · obtain ⟨S,rfl⟩ := e
      obtain ⟨A,B,h1,h2,h3⟩ := hp S
      refine ⟨A,B,?_⟩
      intro U hu
      exact ⟨fun T => (index_eq g T S).trans (h1 T),
        fun hU => h2 (hs U hU S ((index_eq g U S).mp hu).symm),h3⟩
    exact ⟨∅,∅,fun S hS => (e ⟨S,hS⟩).elim⟩
  choose A B hAB using h
  have hm : Monotone (index g) := by
    intro S T hs
    rcases (show g S ≤ g T from hg hs).eq_or_lt with he|he
    · exact ((index_eq g S T).mpr he).le
    exact (index_strict g he).le
  exact ⟨⟨index g,A,B,hm,fun S => (hAB _ S rfl).1⟩,hk,
    fun S hS T e => hs _ hS T ((index_eq g T S).mp e),
    fun S hS => (hAB _ S rfl).2.1 hS,fun S => (hAB _ S rfl).2.2⟩

end ToleranceClocks

import ValuedHulls.Pivot

/-! The two branches of the span-load recurrence. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

namespace Pivot

variable {E D K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype D] (ν : Valuation K Γ) (v : E → D → K) (X : Finset E) (q : ℕ)

def support (S : Finset E) := X.filter (Lin ν v S)

def rich := (X.powersetCard (Fintype.card D)).filter fun S =>
  Fintype.card D + q ≤ #(support ν v X S)

lemma rich_iff (S : Finset E) : S ∈ rich ν v X q ↔
    (S ⊆ X ∧ #S = Fintype.card D) ∧ Fintype.card D + q ≤ #(support ν v X S) := by
  simp only [rich,mem_filter,mem_powersetCard]

variable [DecidableEq E] {ν v X q} {j : E} {i : D}

lemma without (j : E) :
    #(rich ν v (X.erase j) q) ≤ #((rich ν v X q).filter (j ∉ ·)) := by
  apply card_le_card
  intro S h
  obtain ⟨⟨hs,he⟩,hr⟩ := (rich_iff _ _ _ _ _).mp h
  exact mem_filter.mpr ⟨(rich_iff _ _ _ _ _).mpr
    ⟨⟨hs.trans (erase_subset _ _),he⟩,hr.trans (card_le_card
      (filter_subset_filter _ (erase_subset _ _)))⟩,fun h => (mem_erase.mp (hs h)).1 rfl⟩

lemma lower_dimension (i : D) : Fintype.card D = Fintype.card {k : D // k ≠ i} + 1 := by
  have hi := Fintype.card_pos_iff.mpr (show Nonempty D from ⟨i⟩)
  rw [Fintype.card_subtype_compl (fun k => k = i),Fintype.card_subtype_eq]
  omega

lemma with_pivot (hj : j ∈ X) (hmax : ∀ y ∈ X, ν (v y i) ≤ ν (v j i)) :
    #(rich ν (proj v i j) (X.erase j) q) ≤ #((rich ν v X q).filter (j ∈ ·)) := by
  refine card_le_card_of_injOn (insert j) ?_ ?_
  · intro S h
    obtain ⟨⟨hs,he⟩,hr⟩ := (rich_iff _ _ _ _ _).mp h
    have hn : j ∉ S := fun h => (mem_erase.mp (hs h)).1 rfl
    refine mem_filter.mpr ⟨(rich_iff _ _ _ _ _).mpr
      ⟨⟨insert_subset hj (hs.trans (erase_subset _ _)),?_⟩,?_⟩,mem_insert_self _ _⟩
    · rw [card_insert_of_notMem hn,he,lower_dimension i]
    let T := support ν (proj v i j) (X.erase j) S
    have ht : j ∉ T := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have hu : insert j T ⊆ support ν v X (insert j S) := by
      refine insert_subset (mem_filter.mpr ⟨hj,self _ _ (mem_insert_self _ _)⟩) ?_
      intro x hx
      obtain ⟨hx',hl⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_of_mem_erase hx',extend hmax hs (mem_of_mem_erase hx') hl⟩
    refine le_trans ?_ (card_le_card hu)
    rw [card_insert_of_notMem ht,lower_dimension i]
    unfold T
    omega
  intro S h T h' he
  have hs := ((rich_iff _ _ _ _ _).mp h).1.1
  have ht := ((rich_iff _ _ _ _ _).mp h').1.1
  have e := congrArg (fun U : Finset E => U.erase j) he
  simpa only [erase_insert (show j ∉ S from fun h => (mem_erase.mp (hs h)).1 rfl),
    erase_insert (show j ∉ T from fun h => (mem_erase.mp (ht h)).1 rfl)] using e

end Pivot

end ValuedHulls

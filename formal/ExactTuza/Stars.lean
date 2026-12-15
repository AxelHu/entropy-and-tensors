import ExactTuza.Clean

/-! All nondefective rows extending the same facet have an identical block. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

lemma swap_coord (hx : x ∈ s.B i) (hd : x ∉ s.holes i) (hy : y ∈ s.Q i) :
    ∃ j ∈ s.I, s.Q j = insert x ((s.Q i).erase y) := by
  have he : insert x ((s.Q i).erase y) ∈ s.sides :=
    by_contra fun h => hd (mem_filter.mpr ⟨hx,y,hy,h⟩)
  exact mem_image.mp he

lemma Clean.good (hi : s.Clean m i) : i ∉ s.bad := fun e =>
  hi.2 (mem_union_left _ e)

lemma nondefective (hi : i ∈ s.I) (hg : i ∉ s.bad) (x : V) : x ∉ s.holes i := fun he =>
  hg (mem_filter.mpr ⟨hi,card_pos.mpr ⟨x,he⟩⟩)

lemma short_face (hi : i ∈ s.I) (hy : y ∈ s.Q i) : #((s.Q i).erase y)=b-1 := by
  rw [card_erase_of_mem hy,s.width _ hi]

lemma delete_one (hi : i ∈ s.I) (ht : T ⊆ s.Q i) (hn : #T+1=b) :
    ∃ y ∈ s.Q i, (s.Q i).erase y=T := by
  obtain ⟨y,hy,h'⟩ := not_subset.mp (show ¬ s.Q i ⊆ T from
    fun h => by have := card_le_card h; have := s.width _ hi; omega)
  have hs : T ⊆ (s.Q i).erase y := fun x hx =>
    mem_erase.mpr ⟨fun e => h' (e ▸ hx),ht hx⟩
  exact ⟨y,hy,(eq_of_subset_of_card_le hs (by rw [short_face hi hy]; omega)).symm⟩

lemma star_block (hi : i ∈ s.I) (hg : i ∉ s.bad) (ht : T ⊆ s.Q i) (hn : #T+1=b) :
    s.A i = (s.star T).biUnion s.Q := by
  apply Subset.antisymm
  · intro x hx
    rcases mem_union.mp hx with he|he
    · obtain ⟨y,hy,rfl⟩ := delete_one hi ht hn
      obtain ⟨j,hj,hq⟩ := swap_coord he (nondefective hi hg _) hy
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,by rw [hq]; exact subset_insert _ _⟩,
        by rw [hq]; exact mem_insert_self _ _⟩
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,ht⟩,he⟩
  intro v hv
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hv
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  by_cases e : i=j
  · subst j
    exact mem_union_right _ he
  obtain ⟨x,hx,hx'⟩ := cross_at hi hj e
  have hu : insert x T = s.Q j := eq_of_subset_of_card_le (insert_subset hx' hj')
    (by rw [card_insert_of_notMem (fun h => miss hi hx (ht h)),s.width _ hj,hn])
  rw [← hu] at he
  rcases mem_insert.mp he with rfl|he
  · exact mem_union_left _ hx
  exact mem_union_right _ (ht he)

lemma agree (hi : s.Clean m i) (hj : s.Clean m j)
    (ht : T ⊆ s.Q i) (hu : T ⊆ s.Q j) (hn : #T+1=b) : s.A i = s.A j :=
  (star_block hi.1 hi.good ht hn).trans (star_block hj.1 hj.good hu hn).symm

end Sys

end ExactTuza

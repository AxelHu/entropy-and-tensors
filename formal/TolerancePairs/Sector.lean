import TolerancePairs.Chart
import ToleranceTrees.Force

/-! With fixed mandatory labels, the complement of a chart family costs just two more labels. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {W L S : Finset V} {P : Finset V → Prop}

def sector (L W : Finset V) (P : Finset V → Prop) :=
  (L ∪ W).powerset.filter fun S => L ⊆ S ∧ ¬P (S \ L)

lemma minus (S L W : Finset V) : S \ L ⊆ W ↔ S ⊆ L ∪ W := by
  constructor
  · intro h i hi
    by_cases e : i ∈ L
    · exact mem_union_left _ e
    exact mem_union_right _ (h (mem_sdiff.mpr ⟨hi,e⟩))
  intro h i hi
  exact (mem_union.mp (h (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2

@[simp] lemma mem_sector : S ∈ sector L W P ↔ L ⊆ S ∧ S \ L ⊆ W ∧ ¬P (S \ L) := by
  simp only [sector,mem_filter,mem_powerset,minus]
  tauto

lemma sector_cut {i : V} {N : Finset V} (hi : i ∈ W) (hd : Disjoint L W)
    (h : ∀ S ⊆ W, i ∈ S → (P S ↔ S ⊆ N)) :
    sector L W P =
      region 0 {L ∪ N} (insert i L) (L ∪ W) ∪ sector L (W.erase i) P := by
  ext S
  have he : reject 0 {L ∪ N} S ↔ ¬ S \ L ⊆ N := by
    rw [minus]
    simp [reject,card_pos,nonempty_iff_ne_empty]
  have hn : i ∉ L := fun e => disjoint_left.mp hd e hi
  rw [mem_union,mem_sector,mem_region,mem_sector,he,insert_subset_iff,subset_erase,← minus]
  by_cases hs : S \ L ⊆ W
  · by_cases ht : i ∈ S
    · have hu := mem_sdiff.mpr ⟨ht,hn⟩
      simp [ht,hs,hu,h _ hs hu]
    simp [ht,hs]
  simp [hs]

theorem sector_piece {d : ℕ} (hc : #L+2 ≤ d) (hd : Disjoint L W) (hp : Charts P W) :
    Piece d (sector L W P) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases eq_empty_or_nonempty W with rfl | hn
    · by_cases he : P ∅
      · have e : sector L ∅ P = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro S hs
          obtain ⟨_,h,h'⟩ := mem_sector.mp hs
          exact h' ((Subset.antisymm h (empty_subset _)).symm ▸ he)
        rw [e]
        exact .empty
      apply Piece.interval (b:=L) (show #L ≤ d by omega)
      intro S
      rw [mem_sector,minus,union_empty]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by rwa [sdiff_eq_empty_iff_subset.mpr h.2]⟩⟩
    obtain ⟨i,hi,N,h⟩ := hp _ Subset.rfl hn
    rw [sector_cut hi hd h]
    have ha : Piece d (region 0 {L ∪ N} (insert i L) (L ∪ W)) := by
      refine force (y:=L ∪ N) (P:=∅) (d:=d) (t:=0) (L:=insert i L) (U:=L ∪ W)
        (insert_subset (mem_union_right _ hi) subset_union_left) ?_
      intro L' U' _ _ _ _ h'
      refine finish (L:=L') (U:=U') (t:=0) (d:=d) ?_
      have ht := card_insert_le i L
      omega
    have ht := ih _ (erase_ssubset hi) (hd.mono_right (erase_subset _ _))
      (fun Y hY => hp Y (hY.trans (erase_subset _ _)))
    apply ha.join ht
    intro S hs T hT hst
    have hS := (mem_region.mp hs).1.1 (mem_insert_self i L)
    have hi' := mem_sdiff.mpr ⟨hst hS,fun e => disjoint_left.mp hd e hi⟩
    exact (mem_erase.mp ((mem_sector.mp hT).2.1 hi')).1 rfl

end TolerancePairs

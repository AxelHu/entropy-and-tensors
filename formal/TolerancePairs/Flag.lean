import TolerancePairs.Potential

/-! Nonfaces of a two-collapsible complex always contain a nonface on at most three labels. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {K : Family V}
  {x : V} {B W : Finset V}

def Clique (J : Family V) (Y : Finset V) := ∀ i ∈ Y, ∀ j ∈ Y, Edge J i j

def Flag (J : Family V) (Y : Finset V) :=
  ∀ S ⊆ Y, S.Nonempty → Clique J S → S ∈ J

lemma obstruction (hk : Closed K) (hc : Collapses 2 K) (hw : W ∉ K) :
    ∃ S ⊆ W, #S ≤ 3 ∧ S ∉ K := by
  induction hc with
  | empty => exact ⟨∅,empty_subset _,by simp⟩
  | @step K a b ha hb _ ih =>
    by_cases h : a ⊆ W
    · obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬W ⊆ b from fun e => hw (hk e hb.2.1))
      refine ⟨insert i a,insert_subset hi h,
        (card_insert_le _ _).trans (by omega),?_⟩
      intro e
      exact hn (hb.2.2 _ e (subset_insert _ _) (mem_insert_self _ _))
    obtain ⟨S,hs,ht,he⟩ := ih (hk.cut _) (fun e => hw (mem_filter.mp e).1)
    exact ⟨S,hs,ht,fun h' => he (mem_filter.mpr ⟨h',fun e => h (e.trans hs)⟩)⟩

lemma pair_inside {J : Family V} {S : Finset V} (hj : Closed J)
    (hs : S ⊆ W) (hn : W.Nonempty) (hc : Clique J W) (ht : #S ≤ 2) :
    S ∈ J := by
  by_cases h : #S = 2
  · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp h
    exact hc _ (hs (by simp)) _ (hs (by simp))
  obtain ⟨i,hi⟩ := hn
  rcases eq_empty_or_nonempty S with rfl | ⟨j,hj'⟩
  · exact hj (empty_subset _) (hc _ hi _ hi)
  have h' := card_le_one.mp (show #S ≤ 1 by omega)
  apply hj _ (hc _ (hs hj') _ (hs hj'))
  intro u hu
  exact mem_insert.mpr (.inl (h' u hu _ hj'))

theorem flag_link (hk : Closed K) (hc : Collapses 2 K)
    (hb : B ∈ K) : Flag (link K x) B := by
  intro S hs hn h
  rw [mem_link]
  by_contra hh
  obtain ⟨R,hr,ht,he⟩ := obstruction hk hc hh
  have h' : x ∈ R := by
    by_contra h'
    exact he (hk (fun u hu => hs ((mem_insert.mp (hr hu)).resolve_left
      (fun e => h' (e ▸ hu)))) hb)
  have hs' : R.erase x ⊆ S := fun u hu => (mem_insert.mp (hr
    (mem_of_mem_erase hu))).resolve_left (mem_erase.mp hu).1
  have hh' := pair_inside (closed_link hk) hs' hn h
    (by rw [card_erase_of_mem h']; omega)
  rw [mem_link,insert_erase h'] at hh'
  exact he hh'

end TolerancePairs

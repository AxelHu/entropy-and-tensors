import TolerancePairs.Fresh

/-! The full one-deletion collapse and its restricted variant in dimension two. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {K : Family V}

lemma cone_allow (hk : Closed K) {B : Finset V} (hf : Free K ∅ B)
    (D : Finset V) : Collapses 5 (allow D K) := by
  have e : K = B.powerset := by
    ext S
    rw [mem_powerset]
    exact ⟨fun h => hf.2.2 _ h (empty_subset _),fun h => hk h hf.2.1⟩
  have e' : allow D K = (B ∪ D).powerset.filter fun S => #(S \ B) ≤ 1 := by
    ext S
    rw [mem_filter,mem_powerset,← minus,mem_allow,e,mem_powerset]
    constructor
    · rintro (hs|⟨i,hi,hd,h⟩)
      · simp [sdiff_eq_empty_iff_subset.mpr hs]
      rw [mem_powerset] at h
      have hm : S \ B ⊆ {i} := by
        intro j hj
        obtain ⟨ht,hn⟩ := mem_sdiff.mp hj
        exact mem_singleton.mpr (by_contra fun t => hn (h (mem_erase.mpr ⟨t,ht⟩)))
      exact ⟨hm.trans (singleton_subset_iff.mpr hd),(card_le_card hm).trans (by simp)⟩
    rintro ⟨hs,hn⟩
    rcases eq_empty_or_nonempty (S \ B) with he | ⟨i,hi⟩
    · exact .inl (sdiff_eq_empty_iff_subset.mp he)
    refine .inr ⟨i,(mem_sdiff.mp hi).1,hs hi,mem_powerset.mpr ?_⟩
    intro j hj
    by_contra h
    exact (mem_erase.mp hj).1 (card_le_one.mp hn j
      (mem_sdiff.mpr ⟨mem_of_mem_erase hj,h⟩) _ hi)
  rw [e']
  let I := (D \ B).powerset.filter fun S => #S ≤ 1
  let f (A : Finset V) := (A ∪ B).powerset.filter fun S => A ⊆ S
  have he : ((B ∪ D).powerset.filter fun S => #(S \ B) ≤ 1) = I.biUnion f := by
    ext S
    simp only [I,f,mem_filter,mem_powerset,mem_biUnion]
    constructor
    · rintro ⟨hs,hn⟩
      have hd := (minus _ _ _).mpr hs
      refine ⟨S \ B,⟨fun i hi => mem_sdiff.mpr ⟨hd hi,(mem_sdiff.mp hi).2⟩,hn⟩,?_,sdiff_subset⟩
      rw [union_comm,← minus]
    rintro ⟨A,⟨ha,hA⟩,hs,_⟩
    rw [union_comm,← minus] at hs
    exact ⟨(minus _ _ _).mp (hs.trans (ha.trans sdiff_subset)),(card_le_card hs).trans hA⟩
  rw [he]
  apply Piece.ends
  apply Piece.group f (fun S => S \ B) (fun _ _ h => sdiff_subset_sdiff h Subset.rfl)
  · intro A ha
    apply Piece.interval (b:=A ∪ B) ((mem_filter.mp ha).2.trans (show 1 ≤ 5 by decide))
    intro S
    simp [f,and_comm]
  intro A ha S hs
  obtain ⟨hs',ht⟩ := mem_filter.mp hs
  rw [mem_powerset,union_comm,← minus] at hs'
  exact Subset.antisymm hs' (fun i hi => mem_sdiff.mpr
    ⟨ht hi,(mem_sdiff.mp (mem_powerset.mp (mem_filter.mp ha).1 hi)).2⟩)

theorem pairs (hk : Closed K) (hc : Collapses 2 K) (D : Finset V) :
    Collapses 5 (allow D K) := by
  induction hc with
  | empty =>
    rw [show allow D (∅ : Family V) = ∅ by ext; simp]
    exact .empty
  | @step K a b ha hf hc ih =>
    rcases eq_empty_or_nonempty a with rfl|hn
    · exact cone_allow hk hf D
    have h := both hk (.step ha hf hc) hf ha hn D
    rw [← fresh hk hf] at h
    have hs : allow D (cut K a) ⊆ allow D K := by
      intro S he
      rw [mem_allow] at he ⊢
      exact he.imp (fun h => (mem_filter.mp h).1) (fun ⟨i,hi,hd,h⟩ =>
        ⟨i,hi,hd,(mem_filter.mp h).1⟩)
    rw [← sdiff_union_of_subset hs]
    apply h _ _ (ih (hk.cut a))
    intro S hs T ht h'
    exact (mem_sdiff.mp hs).2 (allow_closed (hk.cut a) h' ht)

theorem kim_lew_two (hk : Closed K) (hc : Collapses 2 K) :
    Closed (tolerance 1 K) ∧ Collapses 5 (tolerance 1 K) :=
  ⟨hk.tolerance 1,(tolerance_eq hk).symm ▸ pairs hk hc univ⟩

#print axioms pairs
#print axioms kim_lew_two

end TolerancePairs

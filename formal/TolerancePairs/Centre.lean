import TolerancePairs.Chart

/-! The deletion alternatives from a free pair form two clique complexes with a complete overlap. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {J : Family V}
  {Y B S A : Finset V} {i j : V}

def centre (J : Family V) (A D S : Finset V) :=
  ∃ i ∈ A, i ∈ D ∧ A.erase i ∪ S ∈ J

def side (J : Family V) (Y : Finset V) (p : Prop) (i : V) :=
  Y.filter fun u => p ∧ Edge J i u

lemma side_sub (p : Prop) : side J Y p i ⊆ Y := filter_subset _ _

lemma side_mem {p : Prop} {u : V} (h : u ∈ side J Y p i) : u ∈ Y ∧ p ∧ Edge J i u :=
  mem_filter.mp h

lemma side_test (hj : Closed J) (hf : Flag J B) (hi : i ∈ B)
    (hy : Y ⊆ B) (hs : S ⊆ Y) (hn : S.Nonempty) (p : Prop) :
    (p ∧ insert i S ∈ J) ↔ S ⊆ side J Y p i ∧ Clique J S := by
  constructor
  · rintro ⟨hp,ht⟩
    refine ⟨fun u hu => mem_filter.mpr
      ⟨hs hu,hp,hj (insert_subset_insert i (singleton_subset_iff.mpr hu)) ht⟩,?_⟩
    exact fun u hu v hv => hj ((insert_subset hu (singleton_subset_iff.mpr hv)).trans
      (subset_insert _ _)) ht
  rintro ⟨ht,hc⟩
  obtain ⟨u,hu⟩ := hn
  have he (v) (hv : v ∈ S) := (mem_filter.mp (ht hv)).2.2
  refine ⟨(mem_filter.mp (ht hu)).2.1,hf _ (insert_subset hi (hs.trans hy))
    (insert_nonempty _ _) ?_⟩
  intro v hv z hz
  rcases mem_insert.mp hv with hv|hv <;> rcases mem_insert.mp hz with hz|hz
  · subst v; subst z; exact loop hj (he u hu)
  · subst v; exact he _ hz
  · subst z; exact flip (he _ hv)
  exact hc _ hv _ hz

lemma pair_chart (hj : Closed J) (hf : Flag J B) (h : Exact J B)
    (hy : Y ⊆ B) (hn : Y.Nonempty) (hi : i ∈ B) (hj' : j ∈ B)
    (hij : i ≠ j) (he : ¬Edge J i j) (D : Finset V) :
    Chart (centre J {i,j} D) Y := by
  apply glued_chart (A:=side J Y (j ∈ D) i) (D:=side J Y (i ∈ D) j)
    hj h hy hn (side_sub _) (side_sub _)
  · intro u hu v hv
    obtain ⟨hu1,hu2⟩ := mem_inter.mp hu
    obtain ⟨hv1,hv2⟩ := mem_inter.mp hv
    exact shared hj h hi hj' hij he (hy (side_mem hu1).1)
      (hy (side_mem hv1).1) (side_mem hu1).2.2 (side_mem hu2).2.2
      (side_mem hv1).2.2 (side_mem hv2).2.2
  intro S hs hs'
  rw [or_and_right,← side_test hj hf hi hy hs hs',← side_test hj hf hj' hy hs hs']
  have e : ({i,j} : Finset V).erase j = {i} := by rw [pair_comm,erase_insert (by simp [hij.symm])]
  simp [centre,hij,e]; tauto

theorem centres (hj : Closed J) (hf : Flag J B) (h : Exact J B)
    (ha : A ⊆ B) (hl : #A ≤ 2) (hn : A.Nonempty)
    (he : A ∉ J) (D : Finset V) :
    Charts (centre J A D) (B \ A) := by
  intro Y hy hy'
  have hs := hy.trans sdiff_subset
  by_cases e : #A = 2
  · obtain ⟨i,j,hi,rfl⟩ := card_eq_two.mp e
    exact pair_chart hj hf h hs hy' (ha (by simp)) (ha (by simp)) hi he D
  have hp := card_pos.mpr hn
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show #A = 1 by omega)
  by_cases hi : i ∈ D
  · rw [show centre J {i} D = (fun S => S ∈ J) by funext; simp [centre,hi]]
    exact one_chart hj h hs hy' hf
  obtain ⟨u,hu⟩ := hy'
  refine ⟨u,hu,∅,?_⟩
  intro S _ hu'
  have hx : ¬S ⊆ ∅ := fun e => notMem_empty _ (e hu')
  simp [centre,hi,hx]

end TolerancePairs

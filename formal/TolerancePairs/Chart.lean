import TolerancePairs.Eliminate

/-! A relative complement can be removed by finding one label with an interval of cofaces. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {J : Family V}
  {W B A D : Finset V} {P : Finset V → Prop}

def Chart (P : Finset V → Prop) (W : Finset V) :=
  ∃ i ∈ W, ∃ N : Finset V, ∀ S ⊆ W, i ∈ S → (P S ↔ S ⊆ N)

def Charts (P : Finset V → Prop) (W : Finset V) :=
  ∀ Y ⊆ W, Y.Nonempty → Chart P Y

lemma from_simple {i : V} (hi : i ∈ W) (hs : Simple J A i)
    (h : ∀ S ⊆ W, i ∈ S → (P S ↔ S ⊆ A ∧ Clique J S)) :
    Chart P W := by
  refine ⟨i,hi,A.filter fun j => Edge J i j,?_⟩
  intro S hS hi'
  rw [h S hS hi']
  constructor
  · rintro ⟨h1,h2⟩ j hj
    exact mem_filter.mpr ⟨h1 hj,h2 _ hi' _ hj⟩
  intro hn
  refine ⟨hn.trans (filter_subset _ _),?_⟩
  intro u hu v hv
  obtain ⟨hu',he⟩ := mem_filter.mp (hn hu)
  obtain ⟨hv',he'⟩ := mem_filter.mp (hn hv)
  exact hs _ hu' he _ hv' he'

lemma one_chart (hj : Closed J) (h : Exact J B) (hw : W ⊆ B)
    (hn : W.Nonempty) (hf : Flag J B) : Chart (fun S => S ∈ J) W := by
  obtain ⟨i,hi,_,hs⟩ := outside (C:=∅) hj h hw (by simp [Clique]) (by simpa using hn.ne_empty)
  apply from_simple hi hs
  intro S hS hi'
  refine ⟨fun e => ⟨hS,?_⟩,fun e => hf S (hS.trans hw) ⟨i,hi'⟩ e.2⟩
  exact fun _ hu _ hv => hj (insert_subset hu (singleton_subset_iff.mpr hv)) e

lemma side_chart (hj : Closed J) (h : Exact J B) (hw : W ⊆ B)
    (ha : A ⊆ W) (hd : ¬A ⊆ D) (hc : Clique J (A ∩ D))
    (hp : ∀ S ⊆ W, S.Nonempty → (P S ↔ (S ⊆ A ∨ S ⊆ D) ∧ Clique J S)) :
    Chart P W := by
  obtain ⟨i,hi,hi',hs⟩ := outside hj h (ha.trans hw) hc (fun e => hd
    (e.trans inter_subset_right))
  apply from_simple (ha hi) hs
  intro S hS hi''
  rw [hp _ hS ⟨i,hi''⟩,or_iff_left (show ¬S ⊆ D from
    fun e => hi' (mem_inter.mpr ⟨hi,e hi''⟩))]

lemma glued_chart (hj : Closed J) (h : Exact J B) (hw : W ⊆ B)
    (hn : W.Nonempty) (ha : A ⊆ W) (hd : D ⊆ W) (hc : Clique J (A ∩ D))
    (hp : ∀ S ⊆ W, S.Nonempty → (P S ↔ (S ⊆ A ∨ S ⊆ D) ∧ Clique J S)) :
    Chart P W := by
  by_cases h' : A ⊆ D
  swap
  · exact side_chart hj h hw ha h' hc hp
  by_cases h'' : D ⊆ A
  swap
  · apply side_chart hj h hw hd h'' (inter_comm A D ▸ hc)
    intro S hS he
    rw [or_comm,← hp _ hS he]
  have eq := Subset.antisymm h' h''
  subst D
  by_cases hs : W ⊆ A
  · obtain ⟨i,hi⟩ := hn
    refine ⟨i,hi,W,?_⟩
    intro S hS hi'
    rw [hp _ hS ⟨i,hi'⟩]
    have s := hS.trans hs
    have s' := subset_inter s s
    exact ⟨fun _ => hS,fun _ => ⟨.inl s,fun u hu v hv => hc _ (s' hu) _ (s' hv)⟩⟩
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hs
  refine ⟨i,hi,∅,?_⟩
  intro S hS hi''
  rw [hp _ hS ⟨i,hi''⟩]
  have he : ¬S ⊆ A := fun e => hi' (e hi'')
  have ht : ¬S ⊆ ∅ := fun e => notMem_empty _ (e hi'')
  simp [he,ht]

end TolerancePairs

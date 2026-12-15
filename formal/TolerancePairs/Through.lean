import TolerancePairs.Potential

/-! Patching through the distinguished point by one global change of potential. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {K : Family V} {a b W : Finset V}
  {x : V} {f w : V → V → ℤ}

lemma avoid_one (ha : #a ≤ 2) (hx : x ∈ a) {i j : V}
    (hi : ¬a ⊆ {x,i}) (hj : ¬a ⊆ {x,j}) : ¬a ⊆ {x,i,j} := by
  intro h
  obtain ⟨u,hu,hn⟩ := not_subset.mp hi
  have hu' := (mem_insert.mp (h hu)).resolve_left (fun e => hn (mem_insert.mpr (.inl e)))
  have huj := mem_singleton.mp ((mem_insert.mp hu').resolve_left
    (fun e => hn (mem_insert_of_mem (mem_singleton.mpr e))))
  have hp : ({x,u} : Finset V) ⊆ a := insert_subset hx (singleton_subset_iff.mpr hu)
  have hxu : u ≠ x := fun e => hn (mem_insert.mpr (.inl e))
  have ht : a = {x,u} := (eq_of_subset_of_card_le hp (by simpa [hxu.symm] using ha)).symm
  exact hj (by rw [ht,huj])

lemma through (hk : Closed K) (ha : #a ≤ 2) (hb : Free K a b)
    (hx : x ∈ a) (hxw : x ∉ W)
    (hf : Flat (cut K a) W f) (hm : Agree (cut K a) x W f w)
    (hw : Flat (link K x) W w) :
    ∃ f' : V → V → ℤ, Flat K W f' ∧ Agree K x W f' w := by
  have h : Flat K W f := fun S hS hs =>
    hf S (mem_filter.mpr ⟨hS,fun e => hxw (hs (e hx))⟩) hs
  have hh := hb.1 hx
  obtain ⟨g,hg⟩ := h _ (hk inter_subset_left (show b ∈ K from hb.2.1))
    (show b ∩ W ⊆ W from inter_subset_right)
  obtain ⟨q,hq⟩ := hw (b ∩ W) (mem_link.mpr
    (hk (insert_subset hh inter_subset_left) hb.2.1)) inter_subset_right
  have base : ∃ c : ℤ, ∀ i ∈ b ∩ W, ¬a ⊆ {x,i} → q i - g i = c := by
    by_cases he : ∃ j ∈ b ∩ W, ¬a ⊆ {x,j}
    · obtain ⟨j,hj,hj'⟩ := he
      refine ⟨q j - g j,?_⟩
      intro i hi hi'
      have e := hm i (mem_inter.mp hi).2 j (mem_inter.mp hj).2
        (mem_filter.mpr ⟨hk (insert_subset hh (insert_subset (mem_inter.mp hi).1
          (singleton_subset_iff.mpr (mem_inter.mp hj).1))) hb.2.1,avoid_one ha hx hi' hj'⟩)
      rw [hg _ hi _ hj,hq _ hi _ hj] at e
      omega
    exact ⟨0,fun i hi hi' => (he ⟨i,hi,hi'⟩).elim⟩
  obtain ⟨c,hc⟩ := base
  let t (i : V) := if i ∈ b ∩ W then q i - g i - c else 0
  have hz (i : V) (hi : ¬a ⊆ {x,i}) : t i = 0 := by
    unfold t
    split
    next h => rw [hc i h hi,sub_self]
    rfl
  refine ⟨fun i j => f i j + t j - t i,?_,?_⟩
  · intro S hS hs
    obtain ⟨p,hp⟩ := h S hS hs
    refine ⟨fun i => p i + t i,?_⟩
    intro i hi j hj
    dsimp only
    rw [hp _ hi _ hj]
    omega
  intro i hi j hj he
  dsimp only
  by_cases h' : a ⊆ {x,i,j}
  · obtain ⟨_,hh⟩ := insert_subset_iff.mp (hb.2.2 _ he h')
    obtain ⟨hu,hv⟩ := insert_subset_iff.mp hh
    have hu' := mem_inter.mpr ⟨hu,hi⟩
    have hv' := mem_inter.mpr ⟨singleton_subset_iff.mp hv,hj⟩
    rw [hg _ hu' _ hv',hq _ hu' _ hv']
    simp only [t,if_pos hu',if_pos hv']
    omega
  have hi' : ¬a ⊆ {x,i} := fun e => h' (e.trans (by simp))
  have hj' : ¬a ⊆ {x,j} := fun e => h' (e.trans (by simp))
  rw [hz _ hi',hz _ hj',add_zero,sub_zero]
  exact hm _ hi _ hj (mem_filter.mpr ⟨he,h'⟩)

end TolerancePairs

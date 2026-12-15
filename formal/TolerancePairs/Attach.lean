import TolerancePairs.Potential

/-! Patching the old potentials on a free simplex not cut through the distinguished point. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {K : Family V} {a b W : Finset V}
  {x : V} {f w : V → V → ℤ}

lemma across (hk : Closed K) (ha : #a ≤ 2) (hb : b ∈ K)
    (hf : Flat (cut K a) W f) :
    ∃ g : V → ℤ, ∀ i ∈ b ∩ W, ∀ j ∈ b ∩ W,
      ¬a ⊆ {i,j} → f i j = g j - g i := by
  by_cases hs : b ∩ W ⊆ a
  · refine ⟨fun _ => 0,?_⟩
    intro i hi j hj hn
    have hij : i = j := by
      by_contra h
      have ht : ({i,j} : Finset V) ⊆ a :=
        insert_subset (hs hi) (singleton_subset_iff.mpr (hs hj))
      exact hn (eq_of_subset_of_card_le ht (by simpa [h] using ha)).ge
    subst j
    have hs' := (mem_inter.mp hi).1
    have ht := (mem_inter.mp hi).2
    have ht' : ({i,i} : Finset V) ∈ cut K a :=
      mem_filter.mpr ⟨hk (by simp [hs']) hb,hn⟩
    obtain ⟨g,hg⟩ := hf _ ht' (by simp [ht])
    simpa using hg i (by simp) i (by simp)
  obtain ⟨p,hp,hp'⟩ := not_subset.mp hs
  refine ⟨f p,?_⟩
  intro i hi j hj hn
  apply triangle hf (mem_inter.mp hi).2 (mem_inter.mp hj).2 (mem_inter.mp hp).2
  refine mem_filter.mpr ⟨hk (insert_subset (mem_inter.mp hp).1 (insert_subset
    (mem_inter.mp hi).1 (singleton_subset_iff.mpr (mem_inter.mp hj).1))) hb,?_⟩
  intro h
  exact hn fun z hz => (mem_insert.mp (h hz)).resolve_left (fun e => hp' (e ▸ hz))

lemma attach (hk : Closed K) (ha : #a ≤ 2) (hb : Free K a b)
    (hx : x ∉ a) (hf : Flat (cut K a) W f) (hm : Agree (cut K a) x W f w)
    (hw : Flat (link K x) W w) :
    ∃ f' : V → V → ℤ, Flat K W f' ∧ Agree K x W f' w := by
  have key : ∃ g : V → ℤ, ∀ i ∈ b ∩ W, ∀ j ∈ b ∩ W,
      (¬a ⊆ {i,j} → f i j = g j - g i) ∧ (x ∈ b → w i j = g j - g i) := by
    by_cases h : x ∈ b
    · obtain ⟨g,hg⟩ := hw (b ∩ W) (mem_link.mpr
        (hk (insert_subset h inter_subset_left) hb.2.1)) inter_subset_right
      refine ⟨g,?_⟩
      intro i hi j hj
      refine ⟨fun hn => ?_,fun _ => hg i hi j hj⟩
      rw [← hg i hi j hj]
      apply hm i (mem_inter.mp hi).2 j (mem_inter.mp hj).2
      refine mem_filter.mpr ⟨hk (insert_subset h (insert_subset (mem_inter.mp hi).1
        (singleton_subset_iff.mpr (mem_inter.mp hj).1))) hb.2.1,?_⟩
      intro e
      exact hn fun z hz => (mem_insert.mp (e hz)).resolve_left (fun t => hx (t ▸ hz))
    obtain ⟨g,hg⟩ := across hk ha hb.2.1 hf
    exact ⟨g,fun i hi j hj => ⟨hg i hi j hj,fun e => (h e).elim⟩⟩
  obtain ⟨g,hg⟩ := key
  refine ⟨fun i j => if a ⊆ {i,j} then g j - g i else f i j,?_,?_⟩
  · intro S hS hs
    by_cases h : a ⊆ S
    · have h' := subset_inter (hb.2.2 S hS h) hs
      refine ⟨g,?_⟩
      intro i hi j hj
      dsimp only
      split
      · rfl
      next hn => exact (hg i (h' hi) j (h' hj)).1 hn
    obtain ⟨t,ht⟩ := hf S (mem_filter.mpr ⟨hS,h⟩) hs
    refine ⟨t,?_⟩
    intro i hi j hj
    dsimp only
    rw [if_neg (show ¬a ⊆ {i,j} from fun e =>
      h (e.trans (insert_subset hi (singleton_subset_iff.mpr hj))))]
    exact ht _ hi _ hj
  intro i hi j hj he
  dsimp only
  split
  next h =>
    have ht := hb.2.2 _ he (h.trans (subset_insert _ _))
    obtain ⟨h1,h2⟩ := insert_subset_iff.mp ht
    obtain ⟨h3,h4⟩ := insert_subset_iff.mp h2
    exact ((hg i (mem_inter.mpr ⟨h3,hi⟩) j
      (mem_inter.mpr ⟨singleton_subset_iff.mp h4,hj⟩)).2 h1).symm
  next hn =>
    apply hm _ hi _ hj
    refine mem_filter.mpr ⟨he,?_⟩
    exact fun e => hn fun z hz => (mem_insert.mp (e hz)).resolve_left (fun t => hx (t ▸ hz))

end TolerancePairs

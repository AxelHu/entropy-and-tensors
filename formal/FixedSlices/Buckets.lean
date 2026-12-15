import FixedSlices.Paint

/-! Disjoint large exact-label groups, with a uniform cap on each residual group. -/
noncomputable section
namespace FixedSlices.Buckets
open Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
variable {Ω I J Q : Type*} [Fintype Ω]
  (k : Ω → I) (g : Ω → J) (q : Ω → Q) (T : Ω → ℝ)


def Thick (s : Finset Ω) :=
  ∀ x ∈ s, T x ≤ ((s.filter fun y => g y = g x).card:ℝ)

def Valid (x : Ω) (s : Finset Ω) :=
  (∀ y ∈ s, k y = k x) ∧ Set.InjOn q ↑s ∧ Thick g T s

def family (x : Ω) := (univ : Finset (Finset Ω)).filter (Valid k g q T x)

lemma viable (x : Ω) : (family k g q T x).Nonempty := by
  refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simp [Valid,Thick]

def best (x : Ω) := (exists_max_image (family k g q T x) card (viable k g q T x)).choose

lemma best_spec (x : Ω) : Valid k g q T x (best k g q T x) ∧
    ∀ s, Valid k g q T x s → s.card ≤ (best k g q T x).card := by
  have h := (exists_max_image (family k g q T x) card (viable k g q T x)).choose_spec
  exact ⟨(mem_filter.mp h.1).2,fun s hs => h.2 s (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩

lemma best_eq {x y : Ω} (he : k x = k y) : best k g q T x = best k g q T y := by
  have hf : family k g q T x = family k g q T y := by
    ext s
    simp [family,Valid,he]
  have aux (s t : Finset (Finset Ω)) (hs : s.Nonempty) (ht : t.Nonempty) (e : s = t) :
      (exists_max_image s card hs).choose = (exists_max_image t card ht).choose := by
    subst t; rfl
  exact aux _ _ (viable k g q T x) (viable k g q T y) hf

def used (x : Ω) := decide (q x ∈ (best k g q T x).image q)

lemma residual (ht : ∀ x y, k x = k y → T x = T y) (hpos : ∀ x, 0 < T x)
    (x : Ω) (s : Finset Ω)
    (hs : ∀ y ∈ s, k y = k x ∧ g y = g x ∧ used k g q T y = false)
    (hi : Set.InjOn q ↑s) : (s.card:ℝ) < T x := by
  by_contra! hc
  let b := best k g q T x
  obtain ⟨⟨hb,hb',hd⟩,hm⟩ := best_spec k g q T x
  have miss (y) (hy : y ∈ s) : q y ∉ b.image q := by
    have hz := (hs y hy).2.2
    rw [used,best_eq k g q T (hs y hy).1] at hz
    exact of_decide_eq_false hz
  have inj : Set.InjOn q (↑(b ∪ s) : Set Ω) := by
    intro i hi' j hj' e
    rcases mem_union.mp hi' with h|h <;> rcases mem_union.mp hj' with u|u
    · exact hb' h u e
    · exact (miss _ u (mem_image.mpr ⟨_,h,e⟩)).elim
    · exact (miss _ h (mem_image.mpr ⟨_,u,e.symm⟩)).elim
    · exact hi h u e
  have le : (b ∪ s).card ≤ b.card := by
    apply hm
    refine ⟨fun y hy => (mem_union.mp hy).elim (hb y) (fun hh => (hs y hh).1),inj,?_⟩
    intro y hy
    rcases mem_union.mp hy with h|h
    · refine (hd _ h).trans (Nat.cast_le.mpr (card_le_card ?_))
      exact filter_subset_filter _ subset_union_left
    · rw [ht _ _ (hs y h).1]
      refine hc.trans (Nat.cast_le.mpr (card_le_card ?_))
      exact fun z hz => mem_filter.mpr ⟨mem_union_right _ hz,
        (hs z hz).2.1.trans (hs y h).2.1.symm⟩
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp ((hpos x).trans_le hc))
  have e : b = b ∪ s := eq_of_subset_of_card_le subset_union_left le
  have h : y ∈ b := e.symm ▸ (mem_union_right b hy)
  exact miss y hy (mem_image_of_mem _ h)

end FixedSlices.Buckets

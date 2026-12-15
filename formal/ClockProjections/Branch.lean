import ClockProjections.Ledger

/-! Counting one descent: a common current frame cuts misses once and shares all lower-rank updates. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

variable {T : Type*}

lemma count_cover {M : Type*} {A Z : Finset T} {I : Finset M}
    {f : M → Finset T} {m k l : ℕ}
    (hA : ∀ t ∈ A, t ∉ Z → ∃ i ∈ I, t ∈ f i)
    (hZ : Z.card ≤ m) (hI : I.card ≤ k) (hf : ∀ i ∈ I, (f i).card ≤ l) :
    A.card ≤ m + k*l := by
  have hs : A ⊆ Z ∪ I.biUnion f := by
    intro t ht
    by_cases hz : t ∈ Z
    · exact mem_union_left _ hz
    exact mem_union_right _ (mem_biUnion.mpr (hA t ht hz))
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hZ ?_))
  apply card_biUnion_le.trans
  have h := sum_le_card_nsmul I (fun i => (f i).card) l hf
  rw [smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ hI)

lemma branch {x : T → Row ι} {a b : ι} {Ω A : Finset T} {J : Finset ι}
    {B : Frame ι} {U D : Finset (Row ι)} {P Q δ η : ℝ} {m l : ℕ}
    (hp : 2 ≤ P) (hq : Q ≤ P) (hd : 0 ≤ δ) (hsmall : P^8 * δ ≤ 1)
    (hc : (Fintype.card ι : ℝ) ≤ P) (hη : 3 / P ≤ η)
    (hU : ∀ u ∈ U, Small u P) (hD : ∀ d ∈ D, Small d P)
    (hx : ∀ t ∈ A, Small (x t) P)
    (hbad : ∀ t ∈ A, ¬ Split a b U δ η (x t))
    (hΩ : A ⊆ Ω) (hm : MissBound x a b Q D Ω m)
    (hf : Free B J) (hB : ∀ i, Small (B i) P)
    (h : ∀ t ∈ A, Predicts B (x t) P δ)
    (ih : ∀ A' ⊆ A, ∀ j ∈ J, ∀ B' : Frame ι,
      Free B' (J.erase j) → (∀ i, Small (B' i) (P^13)) →
      (∀ t ∈ A', Predicts B' (x t) (P^13) δ) → A'.card ≤ l) :
    A.card ≤ m + width U D * l := by
  let f (p : Row ι × ι) := A.filter (fun t => Repairs B J P δ (x t) p.1 p.2)
  refine count_cover (f:=f) ?_ (hm A hΩ) (alternatives_card B U D) ?_
  · intro t ht hn
    have hh : Hit x a b Q D A t := by
      by_contra he
      exact hn (mem_filter.mpr ⟨ht,he⟩)
    obtain ⟨d,hd',hg,s,hs,hx'⟩ := hh
    have hg' := hg.trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    have hs' : Predicts B (d * x t) P δ := hx' ▸ h s hs
    obtain ⟨v,hv,j,hj⟩ := repair hp hd hsmall hc hη hf hB (h t ht) hs'
      (hx t ht) hU (hD d hd') hg' (hbad t ht)
    refine ⟨(v,j),mem_product.mpr ⟨?_,mem_univ _⟩,mem_filter.mpr ⟨ht,hj⟩⟩
    rcases hv with ⟨u,hu,rfl⟩ | ⟨i,rfl⟩
    · exact mem_union_left _ (mem_image.mpr ⟨u,hu,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(d,i),mem_product.mpr ⟨hd',mem_univ _⟩,rfl⟩)
  intro p _
  by_cases hn : (f p).Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨hj,hf',hB',_⟩ := (mem_filter.mp ht).2
    exact ih (f p) (filter_subset _ _) p.2 hj (pivot B p.1 p.2) hf' hB'
      (fun _ hs => (mem_filter.mp hs).2.2.2.2)
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

end ClockProjections

import TolerancePairs.Separator

/-! A simplicial label can be found outside any prescribed proper clique. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {J : Family V} {W B C : Finset V}

def Simple (J : Family V) (W : Finset V) (i : V) :=
  ∀ u ∈ W, Edge J i u → ∀ v ∈ W, Edge J i v → Edge J u v

lemma choose_colour {A : Finset V} {p : V → ℤ} (hp : Constant J A p)
    (hc : Clique J C) {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hne : p x ≠ p y) :
    ∃ i ∈ A, (∃ j ∈ A, p i ≠ p j) ∧ ∀ u ∈ A, p u = p i → u ∉ C := by
  by_cases h : ∃ u ∈ A, p u = p x ∧ u ∈ C
  · obtain ⟨u,hu,he,hu'⟩ := h
    refine ⟨y,hy,⟨x,hx,hne.symm⟩,?_⟩
    intro v hv e hv'
    exact hne (he.symm.trans ((hp u hu v hv (hc u hu' v hv')).trans e))
  exact ⟨x,hx,⟨y,hy,hne⟩,fun u hu e hu' => h ⟨u,hu,e,hu'⟩⟩

theorem outside (hj : Closed J) (h : Exact J B) (hw : W ⊆ B)
    (hc : Clique J C) (hn : ¬W ⊆ C) :
    ∃ i ∈ W, i ∉ C ∧ Simple J W i := by
  induction W using Finset.strongInductionOn generalizing C with
  | _ W ih =>
    by_cases hl : ∀ i ∈ W, Edge J i i
    swap
    · push Not at hl
      obtain ⟨i,hi,he⟩ := hl
      exact ⟨i,hi,fun e => he (hc i e i e),fun _ _ h => (he (loop hj h)).elim⟩
    by_cases hW : Clique J W
    · obtain ⟨i,hi,hi'⟩ := not_subset.mp hn
      exact ⟨i,hi,hi',fun _ hu _ _ hv _ => hW _ hu _ hv⟩
    unfold Clique at hW
    push Not at hW
    obtain ⟨x,hx,y,hy,he⟩ := hW
    have hxy : x ≠ y := by rintro rfl; exact he (hl _ hx)
    obtain ⟨A,ha,hx',hy',⟨p,hp,hne⟩,hs⟩ := separator hj h hw hx hy hxy he hl
    obtain ⟨u,hu,⟨v,hv,huv⟩,hex⟩ := choose_colour hp hc hx' hy' hne
    let D := W.filter fun i => i ∉ A ∨ p i = p u
    have hd : D ⊂ W := by
      refine ⟨filter_subset _ _,?_⟩
      intro t
      exact huv (((mem_filter.mp (t (ha hv))).2.resolve_left (not_not.mpr hv)).symm)
    have h' : ¬D ⊆ W \ A := fun t => (mem_sdiff.mp
      (t (show u ∈ D from mem_filter.mpr ⟨ha hu,.inr rfl⟩))).2 hu
    obtain ⟨i,hi,hi',ht⟩ := ih D hd (hd.1.trans hw) hs h'
    have hh := hd.1 hi
    have ha' : i ∈ A := by_contra fun e => hi' (mem_sdiff.mpr ⟨hh,e⟩)
    have e := (mem_filter.mp hi).2.resolve_left (not_not.mpr ha')
    have go (j) (hj' : j ∈ W) (he' : Edge J i j) : j ∈ D := by
      apply mem_filter.mpr
      refine ⟨hj',or_iff_not_imp_left.mpr ?_⟩
      intro hj''
      exact (hp _ ha' _ (not_not.mp hj'') he').symm.trans e
    exact ⟨i,hh,hex _ ha' e,fun j hj' e' k hk e'' =>
      ht _ (go j hj' e') e' _ (go k hk e'') e''⟩

#print axioms outside

end TolerancePairs

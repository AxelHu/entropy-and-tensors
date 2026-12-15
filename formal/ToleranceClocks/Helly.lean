import ToleranceClocks.Separation

/-! A strict-sublevel Helly certificate bounds each minimal basis, saving one place on faces. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

namespace Basin
variable {p : Basin V E} {r : V → ℝ} {S T : Finset V} {x : E}

open Module

variable [FiniteDimensional ℝ E] {K : Family V}

lemma certificate (p : Basin V E) (r : V → ℝ) (S : Finset V) :
    ∃ L ⊆ labels S, #L ≤ finrank ℝ E + 1 ∧
      ∀ x ∈ p.X, ¬∀ i ∈ L, p.bill r i x < p.val r S := by
  let F (i : Option V) := p.X ∩ {x | x ∈ (Set.univ : Set E) ∧ p.bill r i x < p.val r S}
  have hc (i) (_ : i ∈ labels S) : Convex ℝ (F i) :=
    p.cv.inter ((p.bill_strict r i).convexOn.convex_lt _)
  by_contra hn
  have ne : (⋂ i ∈ labels S, F i).Nonempty := by
    apply Convex.helly_theorem' hc
    intro I hi ht
    by_contra h'
    apply hn
    refine ⟨I,hi,ht,?_⟩
    intro x hx he
    exact h' ⟨x,Set.mem_iInter₂.mpr fun i h => ⟨hx,Set.mem_univ _,he i h⟩⟩
  obtain ⟨x,hx⟩ := ne
  have hx' := Set.mem_iInter₂.mp hx
  have he : x ∈ p.X := (hx' none (ground S)).1
  exact (lt_irrefl (p.val r S)) (all_lt he fun i hi => (hx' i hi).2.2)

lemma basis_size (h : FitsSets p K) (hr : valid r)
    (hm : ∀ i ∈ S, p.val r (S.erase i) ≠ p.val r S) :
    (S ∈ K → #S ≤ finrank ℝ E) ∧ #S ≤ finrank ℝ E + 1 := by
  obtain ⟨L,hl,hs,he⟩ := p.certificate r S
  have ht : S.image some ⊆ L := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    by_contra hn
    have hw := lt_of_le_of_ne (p.mono r (show S.erase i ⊆ S from erase_subset _ _)) (hm i hi)
    apply he _ (p.inside r (S.erase i))
    intro k hk
    apply lt_of_le_of_lt (p.term r ?_) hw
    cases k with
    | none => exact ground _
    | some j =>
      exact active.mpr (mem_erase.mpr ⟨fun e => hn (e ▸ hk),active.mp (hl hk)⟩)
  have eq : #(S.image some) = #S := card_image_of_injective _ (Option.some_injective _)
  refine ⟨?_,eq.ge.trans ((card_le_card ht).trans hs)⟩
  intro hS
  have h0 : none ∈ L := by
    by_contra hn
    obtain ⟨x,hx,hw⟩ := slack h hr hS
    apply he x hx
    intro k hk
    cases k with
    | none => exact (hn hk).elim
    | some i => exact lt_of_lt_of_le (hw _ (active.mp (hl hk))) (nonnegative h r S)
  have hh := (card_le_card (insert_subset h0 ht)).trans hs
  rw [card_insert_of_notMem (by simp),eq] at hh
  omega

#print axioms basis_size

end Basin

end ToleranceClocks

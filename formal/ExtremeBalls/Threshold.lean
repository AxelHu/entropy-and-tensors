import ToleranceClocks.Lower

/-! Extracting a critical subhypergraph at a strict monotone level. No LP-type or uniqueness assumption is needed. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical

open ToleranceClocks
variable {W : Type} {I : Finset (Finset W)} {k r : ℕ}

def Unhit (I : Finset (Finset W)) (k : ℕ) :=
  ∀ D : Finset W, #D ≤ k → ¬ Covers I id D

lemma critical_part (h : Unhit I k) :
    ∃ J ⊆ I, Critical k J id := by
  let C := I.powerset.filter (fun J => Unhit J k)
  have hm : I ∈ C := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩
  obtain ⟨J,hj,he⟩ := exists_min_image C Finset.card ⟨_,hm⟩
  obtain ⟨hs,hu⟩ := mem_filter.mp hj
  have hsub := mem_powerset.mp hs
  refine ⟨J,hsub,?_,hu⟩
  intro B hb
  have hn : ¬ Unhit (J.erase B) k := by
    intro h'
    have hh := he _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset B J).trans hsub),h'⟩)
    exact (card_lt_card (erase_ssubset hb)).not_ge hh
  unfold Unhit at hn
  push Not at hn
  obtain ⟨D,hd,hc⟩ := hn
  refine ⟨D,hd,missed.mp ?_,fun A ha e => hc A (mem_erase.mpr ⟨e,ha⟩)⟩
  intro he'
  apply hu D hd
  intro A ha
  by_cases e : A = B
  · exact e.symm ▸ he'
  exact hc _ (mem_erase.mpr ⟨e,ha⟩)

lemma unhit_bound [DecidableEq W] (h : Unhit I k) (hn : ∀ A ∈ I, A.Nonempty)
    (hs : ∀ A ∈ I, #A ≤ r) :
    ∃ J ⊆ I, Unhit J k ∧ #(J.biUnion id) ≤ eta r (k+1) := by
  obtain ⟨J,hj,hc⟩ := critical_part h
  refine ⟨J,hj,hc.2,?_⟩
  have he := support_le (pad_critical hc (fun i hi => hn i (hj hi)) r)
    (fun i hi => pad_size (hs i (hj hi)))
  have ha : (J.biUnion id).image Sum.inl ⊆ J.biUnion (pad r id) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j,hj,old_mem.mpr he⟩
  have hb := (card_le_card ha).trans he
  rwa [card_image_of_injective _ Sum.inl_injective] at hb

end ExtremeBalls

import CriticalSlices.Minimal
import CriticalSlices.Nest
import CriticalSlices.Rich
import FixedSlices

/-! Critical directions, their gap, and a single survivor containing all
points of full slice dimension in the largest direction. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open MeasureTheory
variable {X Y : Set E} {D : SIFS A E} {d : ℝ} {V : Submodule ℝ E}

lemma Gap.outside (hg : Gap D d V) (hk : IsCompact X) (hx : X.Nonempty)
    (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (hd : 0 ≤ d) (he : dimH X ≤ ENNReal.ofReal d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W, D.Stable W → ¬ W ≤ V → ∀ Y, Carrier X d Y →
      dimH X + ENNReal.ofReal ε ≤ dimH (shadow W '' Y) + finrank ℝ W := by
  obtain ⟨ε,hε,h⟩ := hg.gain hk hx ha hd he
  refine ⟨ε,hε,fun W hw hn Y hy => ?_⟩
  refine (add_le_add he (le_refl _)).trans ?_
  rw [←ENNReal.ofReal_add hd hε.le,
    show d + ε = d - finrank ℝ W + ε + finrank ℝ W by ring]
  exact ENNReal.ofReal_add_le.trans (add_le_add (h W hw hn Y hy) (by
    rw [ENNReal.ofReal_natCast]))

lemma stratum (hl : Flat D d V) (hv : D.Stable V) (hd : 0 < d)
    (hs : d*D.chi < D.μ.H id) (hk : IsCompact X) (hn : X.Nonempty)
    (hx : X = ⋃ a, D.letter a '' X) (he : dimH X = ENNReal.ofReal d)
    (hV : (finrank ℝ V : ℝ) ≤ d)
    (hG : dimH (shadow V '' Good V X) + finrank ℝ V = dimH X)
    (hF : dimH (Good V X) = dimH X) :
    ∃ Y ⊆ X, Carrier X d Y ∧ Good V X ⊆ Y ∧ dimH Y = dimH X ∧
      ∀ W ≤ V, dimH (shadow W '' Y) + finrank ℝ W = dimH X := by
  obtain ⟨Z,hZ,hc,hz⟩ := hl.minimal hv hd hs hk hn hx he.le hV
  let Y := Z ∪ Good V X
  have hY : Y ⊆ X := Set.union_subset hZ fun _ hx => hx.1
  have hi : Good V X ⊆ Y := Set.subset_union_right
  have hD := le_antisymm (dimH_mono hY) (hF.ge.trans (dimH_mono hi))
  refine ⟨Y,hY,?_,hi,hD,fun W hw => ?_⟩
  · obtain ⟨T,hT,ht⟩ := hc
    exact ⟨T,hT,ht.trans (Set.union_subset_union_left _ Set.subset_union_left)⟩
  have hu : dimH (shadow V '' Z) + finrank ℝ V ≤ dimH X := by
    refine (add_le_add hz (le_refl _)).trans ?_
    rw [he,←ENNReal.ofReal_natCast,←ENNReal.ofReal_add (sub_nonneg.mpr hV)
      (by positivity),sub_add_cancel]
  have hb := hk.isBounded.subset hY
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  refine le_antisymm ((shadow_nest V hw hb).trans ?_) (hD.ge.trans ?_)
  · unfold Y
    rw [Set.image_union,dimH_union,←max_add_add_right]
    exact max_le hu hG.le
  exact shadow_lift W (le_max_right R 0) fun y hy => (hR y hy).trans (le_max_left _ _)

end FixedSlices

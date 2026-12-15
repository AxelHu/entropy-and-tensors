import FixedSlices.Core
import FixedSlices.SliceBound

/-! The entire parameter set of full fibres has the same dimension as the compact footprint. -/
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

theorem all_parameters (V : Submodule ℝ E) (hv : 0 < finrank ℝ V)
    {X F : Set E} (hk : IsCompact X) (hi : F ⊆ Good V X)
    (hf : dimH (shadow V '' F) + finrank ℝ V = dimH X) :
    dimH (shadow V '' Good V X) + finrank ℝ V = dimH X := by
  suffices he : dimH (shadow V '' Good V X) ≤ dimH (shadow V '' F) by
    rwa [le_antisymm he (dimH_mono (Set.image_mono hi))]
  by_contra! hg
  obtain ⟨a,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hg
  have ha : 0 < a := ENNReal.ofReal_pos.mp (bot_le.trans_lt h₁)
  let p := dimH (shadow V '' F)
  let k := (finrank ℝ V : ℝ)
  have he := ENNReal.toReal_lt_of_lt_ofReal h₁
  have hn : 0 < k := Nat.cast_pos.mpr hv
  obtain ⟨b,hu,hb⟩ := exists_between (show max 0 (p.toReal+k-a) < k from
    max_lt hn (by unfold p; linarith only [he]))
  rw [max_lt_iff] at hu
  apply h₂.not_ge
  refine slice_bound (shadow V) hk ?_ ha hu.1 ?_ ?_
  · intro x y
    rw [dist_eq_norm,←map_sub,dist_eq_norm]
    exact shadow_bound _ _
  · rw [←hf,←ENNReal.ofReal_natCast,←ENNReal.ofReal_toReal
      (ne_of_lt (h₁.trans_le le_top)),←ENNReal.ofReal_add ENNReal.toReal_nonneg hn.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos ha hu.1)).mpr
      (by change p.toReal+k < _; linarith only [hu.2])
  rintro _ ⟨x,hx,rfl⟩
  simp only [shadow_eq V,hx.2]
  rw [←ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_lt_ofReal_iff hn).mpr hb

end FixedSlices

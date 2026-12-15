import FixedSlices.Footprint
import SimilaritySlices

/-! A single direction works at every point of a compact subset of full dimension. -/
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

def Good (V : Submodule ℝ E) (X : Set E) :=
  {x ∈ X | dimH {y ∈ X | y - x ∈ V} = finrank ℝ V}

theorem fixed_core (D : SIFS A E) (hf : D.Full) (he : FreeMaps D)
    {X : Set E} (hk : IsCompact X) (hn : X.Nonempty) (hx : X = ⋃ a, D.letter a '' X)
    (h₁ : dimH X < finrank ℝ E) (h₂ : dimH X < ENNReal.ofReal (D.μ.H id / D.chi)) :
    ∃ V : Submodule ℝ E, 0 < finrank ℝ V ∧ finrank ℝ V < finrank ℝ E ∧ D.preserves V ∧
      ∃ F : Set E, F ⊆ X ∧ IsCompact F ∧ dimH F = dimH X ∧
      (dimH (shadow V '' F) + finrank ℝ V = dimH X) ∧
      (∀ x ∈ F, dimH {z ∈ F | z - x ∈ V} = finrank ℝ V) ∧
      F ⊆ Good V X ∧ dimH (Good V X) = dimH X := by
  have ha (a) : Set.MapsTo (D.letter a) X X :=
    fun x h => hx.ge (Set.mem_iUnion.mpr ⟨a,_,h,rfl⟩)
  let d := (dimH X).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have heq : dimH X = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal (ne_of_lt (h₂.trans_le le_top))).symm
  rw [heq] at h₁ h₂
  have hch := (lt_div_iff₀ D.chi_pos).mp ((ENNReal.ofReal_lt_ofReal_iff
    (ENNReal.ofReal_pos.mp (bot_le.trans_lt h₂))).mp h₂)
  obtain ⟨V,hv,hk',hk'',h⟩ := abundant D hf he hk hn hx hd heq hch
  obtain ⟨s⟩ := Tower.exists_tower h
  have hi := s.inside hk.isClosed hn ha
  have hs : dimH s.core = dimH X :=
    le_antisymm (dimH_mono hi) (heq.le.trans s.full)
  have hn' : finrank ℝ V < finrank ℝ E := by
    have hm := (ENNReal.ofReal_le_ofReal hk'').trans_lt h₁
    rw [ENNReal.ofReal_natCast] at hm
    exact_mod_cast hm
  refine ⟨V,hk',hn',(D.stable_iff V).mp hv,s.core,hi,s.compact,hs,?_,s.full_slice hv,?_⟩
  · rw [le_antisymm (s.at_most hv hk hn ha hd heq.le) s.at_least,
      ← ENNReal.ofReal_natCast,←ENNReal.ofReal_add (sub_nonneg.mpr hk'') (by positivity),
      sub_add_cancel,←heq]
  have hg : s.core ⊆ Good V X := by
    intro x hx'
    refine ⟨hi hx',le_antisymm (SIFS.slice_upper V X x) ?_⟩
    rw [←s.full_slice hv x hx']
    exact dimH_mono (fun _ h => ⟨hi h.1,h.2⟩)
  exact ⟨hg,le_antisymm (dimH_mono (fun _ h => h.1)) (hs.ge.trans (dimH_mono hg))⟩

end FixedSlices

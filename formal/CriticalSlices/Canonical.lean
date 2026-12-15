import CriticalSlices.Absolute

/-! One invariant space witnesses both critical projection rigidity and
full-dimensional sliced compacta. -/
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

theorem canonical (D : SIFS A E) (hf : D.Full) (he : FreeMaps D)
    {X : Set E} (hk : IsCompact X) (hn : X.Nonempty) (hx : X = ⋃ a, D.letter a '' X)
    (h₁ : dimH X < finrank ℝ E) (h₂ : dimH X < ENNReal.ofReal (D.μ.H id / D.chi)) :
    ∃ V : Submodule ℝ E, 0 < finrank ℝ V ∧ finrank ℝ V < finrank ℝ E ∧ D.preserves V ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ W, ¬ W ≤ V →
        ∀ Y, Carrier X (dimH X).toReal Y →
          dimH X + ENNReal.ofReal ε ≤ dimH (shadow W '' Y) + finrank ℝ W) ∧
      (∃ Y ⊆ X, Carrier X (dimH X).toReal Y ∧ Good V X ⊆ Y ∧ dimH Y = dimH X ∧
        ∀ W ≤ V, dimH (shadow W '' Y) + finrank ℝ W = dimH X) ∧
      (∃ F ⊆ Good V X, IsCompact F ∧ dimH F = dimH X ∧
        (dimH (shadow V '' F) + finrank ℝ V = dimH X) ∧
        ∀ x ∈ F, dimH {z ∈ F | z - x ∈ V} = finrank ℝ V) := by
  have ha (a) : Set.MapsTo (D.letter a) X X :=
    fun x h => hx.ge (Set.mem_iUnion.mpr ⟨a,_,h,rfl⟩)
  let d := (dimH X).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have heq : dimH X = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal (ne_of_lt (h₂.trans_le le_top))).symm
  rw [heq] at h₁ h₂
  have hch := (lt_div_iff₀ D.chi_pos).mp ((ENNReal.ofReal_lt_ofReal_iff
    (ENNReal.ofReal_pos.mp (bot_le.trans_lt h₂))).mp h₂)
  obtain ⟨V,hv,hk',hl,hg,hk'',h⟩ := rich D hf he hk hn hx hd heq hch
  obtain ⟨s⟩ := Tower.exists_tower h
  have hi := s.inside hk.isClosed hn ha
  have hs : dimH s.core = dimH X :=
    le_antisymm (dimH_mono hi) (heq.le.trans s.full)
  have hn' : finrank ℝ V < finrank ℝ E := by
    have hm := (ENNReal.ofReal_le_ofReal hk'').trans_lt h₁
    rw [ENNReal.ofReal_natCast] at hm
    exact_mod_cast hm

  have hπ : dimH (shadow V '' s.core) + finrank ℝ V = dimH X := by
    rw [le_antisymm (s.at_most hv hk hn ha hd heq.le) s.at_least,
      ← ENNReal.ofReal_natCast,←ENNReal.ofReal_add (sub_nonneg.mpr hk'') (by positivity),
      sub_add_cancel,←heq]
  have hG : s.core ⊆ Good V X := by
    intro x hx'
    refine ⟨hi hx',le_antisymm (SIFS.slice_upper V X x) ?_⟩
    rw [←s.full_slice hv x hx']
    exact dimH_mono (fun _ h => ⟨hi h.1,h.2⟩)

  refine ⟨V,hk',hn',(D.stable_iff V).mp hv,?_,?_,s.core,hG,s.compact,hs,hπ,s.full_slice hv⟩
  · exact hg.absolute hk hn hx hd heq.le
  · have hp := (Nat.cast_pos (α:=ℝ)).mpr (show 0 < finrank ℝ V from hk')
    exact stratum hl hv (hp.trans_le hk'') hch hk hn hx heq hk''
      (all_parameters V hk' hk hG hπ)
      (le_antisymm (dimH_mono (fun _ h => h.1)) (hs.ge.trans (dimH_mono hG)))

end FixedSlices

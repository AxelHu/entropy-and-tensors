import CriticalSlices.Adaptive
import CriticalSlices.Readout

/-! A Hausdorff gap for every co-large survivor, without invariance
of the tested direction. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {A B : Type u} [Fintype A] [Fintype B] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {D : SIFS A E} {V S : Submodule ℝ E} {d δ η t R C : ℝ}

variable {X Y : Set E} {b : ℝ}

lemma Carrier.absolute (hy : Carrier X d Y) (s : Forest D V d b)
    (hk : IsCompact X) (hn : X.Nonempty) (hx : X = ⋃ a, D.letter a '' X) :
    ENNReal.ofReal (d-b) ≤ dimH (shadow V '' Y) := by
  obtain ⟨F,hF,ht⟩ := s.code hk hn hx
  letI : ∀ i, MeasurableSpace (s.alph i) := fun _ => ⊤
  letI : ∀ i, MeasurableSingletonClass (s.alph i) := fun _ => ⟨fun _ => trivial⟩
  have he := hy.survives (stream s.alph) F hF
    (stream_thin s.alph s.time s.size F (s.recover ht))
  have h := projection_thin s.alph s.time s.size (fun x => shadow V (F x))
    (s.branches ht)
  refine lower_positive _ _ (ne_of_gt ?_) h
  exact (bot_lt_iff_ne_bot.mpr he).trans_le (measure_mono fun x hx => ⟨_,hx,rfl⟩)

omit [FiniteDimensional ℝ E] in
lemma unit_off {W : Submodule ℝ E} (h : ¬ W ≤ V) :
    ∃ z ∉ V, ‖z‖ = 1 ∧ ℝ ∙ z ≤ W := by
  obtain ⟨x,hx,hy⟩ := Set.not_subset.mp (show ¬ (W : Set E) ⊆ (V : Set E) from h)
  have h₀ : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr fun he => hy (he.symm ▸ V.zero_mem)
  refine ⟨‖x‖⁻¹ • x,fun e => hy ?_,?_,(Submodule.span_singleton_le_iff_mem _ _).mpr
    (W.smul_mem _ hx)⟩
  · simpa [h₀] using V.smul_mem ‖x‖ e
  rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ h₀]

theorem Gap.absolute (hg : Gap D d V) (hk : IsCompact X) (hn : X.Nonempty)
    (hx : X = ⋃ a, D.letter a '' X)
    (hd : 0 ≤ d) (he : dimH X ≤ ENNReal.ofReal d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W, ¬ W ≤ V → ∀ Y, Carrier X d Y →
      dimH X + ENNReal.ofReal ε ≤ dimH (shadow W '' Y) + finrank ℝ W := by
  have ha (a) : Set.MapsTo (D.letter a) X X :=
    fun x h => hx.ge (Set.mem_iUnion.mpr ⟨a,_,h,rfl⟩)
  obtain ⟨ε,hε,h⟩ := hg.rotate hk hn ha hd he
  refine ⟨ε,hε,fun W hw Y hy => ?_⟩
  obtain ⟨z,hz,hz',h₀⟩ := unit_off hw
  obtain ⟨s⟩ := h z hz hz'
  have hh : Carrier X d (X ∩ Y) := by
    obtain ⟨T,hT,ht⟩ := hy
    exact ⟨T,hT,fun x hx => (ht hx).imp_left fun hy => ⟨hx,hy⟩⟩
  refine le_trans ?_ (add_le_add (dimH_mono (Set.image_mono (show X ∩ Y ⊆ Y from Set.inter_subset_right))) le_rfl)
  refine le_trans ?_ (shadow_nest W h₀ (hk.isBounded.subset Set.inter_subset_left))
  rw [finrank_span_singleton (show z ≠ 0 from fun e => hz (e.symm ▸ V.zero_mem))]
  refine (add_le_add he (le_refl _)).trans ?_
  rw [←ENNReal.ofReal_add hd hε.le,show d + ε = d - (1-ε) + 1 by ring]
  exact ENNReal.ofReal_add_le.trans (add_le_add (hh.absolute s hk hn hx) (by simp))

end FixedSlices

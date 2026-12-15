import CriticalSlices.Strips

/-! Dimension loss under arbitrary projections, without a measurability assumption. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Submodule ℝ E) {R r a : ℝ} {Y : Set E}


lemma lift_at (hR : 0 ≤ R) (hY : ∀ y ∈ Y, ‖y‖ ≤ R)
    (h : dimH (shadow V '' Y) < ENNReal.ofReal a) :
    dimH Y ≤ ENNReal.ofReal (a + finrank ℝ V) := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have ha := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  let u (n : ℕ) := 1/((n:ℝ)+1)
  have hu (n) : 0 < u n := by unfold u; positivity
  have h₁ (n) : u n ≤ 1 := by
    unfold u
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  choose z r hz hr hs using fun n => cheap_balls ha (hu n) h (ε:=1) one_pos
  let c := (finrank ℝ V:ℝ)+2
  let C := ENNReal.ofReal ((2*R+3)^(finrank ℝ V)*c^(a+(finrank ℝ V:ℝ)))
  have ht : Tendsto (fun n => ENNReal.ofReal (c*u n)) atTop (𝓝 0) := by
    simpa [u] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c)
  let I (n : ℕ) := Σ i, ↥(strips V R (r n i))
  let t (n : ℕ) (i : I n) := sliceCover V (z n i.1) (r n i.1) i.2
  have hcov (n : ℕ) : Y ⊆ ⋃ i : I n, t n i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hz n (Set.mem_image_of_mem _ hx))
    exact Set.mem_iUnion.mpr ⟨⟨i,_,strip_mem V (hr n i).1 (hY x hx)⟩,hi,rfl⟩
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ a + finrank ℝ V)]
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top (b:=C) ENNReal.ofReal_ne_top ?_
  refine (Measure.hausdorffMeasure_le_liminf_tsum (ι:=I) _ Y _ ht t
    (Eventually.of_forall fun n i => (strip_width V _ (hr n i.1).1 _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hr n i.1).2 (by positivity))))
    (Eventually.of_forall hcov)).trans ?_
  refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => ?_))
  have e := ENNReal.tsum_sigma (fun i (j : ↥(strips V R (r n i))) =>
    ediam (sliceCover V (z n i) (r n i) j) ^ (a + (finrank ℝ V:ℝ)))
  refine e.le.trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right' (hs n) (a:=C))
  rw [←ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [tsum_fintype]
  exact strip_cost _ hR (hr n i).1 ((hr n i).2.trans (h₁ n)) ha (z n i)

lemma shadow_lift (hR : 0 ≤ R) (hY : ∀ y ∈ Y, ‖y‖ ≤ R) :
    dimH Y ≤ dimH (shadow V '' Y) + finrank ℝ V := by
  by_contra! h
  obtain ⟨a,_,ha,hb⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have h₀ := ENNReal.toReal_lt_of_lt_ofReal ha
  rw [ENNReal.toReal_add (ne_of_lt (lt_of_le_of_lt le_self_add ha |>.trans_le le_top))
    (by finiteness),ENNReal.toReal_natCast] at h₀
  have hu : dimH (shadow V '' Y) < ENNReal.ofReal (a-finrank ℝ V) := by
    rw [←ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt le_self_add ha |>.trans_le le_top))]
    have hn : 0 ≤ (dimH (shadow V '' Y)).toReal := ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have he := lift_at V hR hY hu
  rw [sub_add_cancel] at he
  exact hb.not_ge he

end FixedSlices

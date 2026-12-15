import FixedSlices.Weighted

/-! The two finite-cover properties of Hausdorff dimension used in the slicing bound. -/
noncomputable section
namespace FixedSlices
open Filter Topology Finset MeasureTheory Metric SimilarityDimension
open scoped Classical
variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {a b R T : ℝ} {Y : Set N}


def Cheap (Y : Set N) (R a : ℝ) : Prop :=
  ∃ (z : ℕ → N) (r : ℕ → ℝ) (s : Finset ℕ), (∀ i, 0 < r i ∧ r i ≤ R) ∧
    (Y ⊆ ⋃ i ∈ s, closedBall (z i) (r i)) ∧ ∑ i ∈ s, (r i)^a < 1

lemma cheap_mono (h : Cheap Y R a) (hR : R ≤ T) : Cheap Y T a := by
  obtain ⟨z,r,s,hr,hs,h⟩ := h
  exact ⟨z,r,s,fun i => ⟨(hr i).1,(hr i).2.trans hR⟩,hs,h⟩

lemma radius_width (z : N) (r : ℝ) :
    ediam (closedBall z r) ≤ ENNReal.ofReal (2*r) := by
  refine ediam_le_of_forall_dist_le fun x hx y hy => ?_
  linarith only [mem_closedBall.mp hx,mem_closedBall.mp hy,dist_triangle_right x y z]

lemma cheap_upper (ha : 0 < a) (h : ∀ R : ℝ, 0 < R → Cheap Y R a) :
    dimH Y ≤ ENNReal.ofReal a := by
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  let L (n : ℕ) := 1 / ((n:ℝ)+1)
  choose z r s hr hs hc using fun n => h (L n) (by unfold L; positivity)
  have ht : Tendsto L atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto (fun n => ENNReal.ofReal (2*L n)) atTop (𝓝 0) :=
    by simpa using ENNReal.tendsto_ofReal (ht.const_mul 2)
  rw [ENNReal.ofReal_eq_coe_nnreal ha.le]
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b:=ENNReal.ofReal ((2:ℝ)^a)) ?_
  refine (Measure.hausdorffMeasure_le_liminf_sum (ι:=fun n => ↥(s n)) a Y _ ht'
    (fun n i => closedBall (z n i) (r n i)) (Eventually.of_forall ?_)
    (Eventually.of_forall ?_)).trans ?_
  · exact fun n i => (radius_width _ _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hr n _).2 (by norm_num)))
  · intro n x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs n hx)
    obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  refine liminf_le_of_frequently_le (Eventually.of_forall ?_).frequently
  intro n
  calc
    _ ≤ ∑ i : ↥(s n), ENNReal.ofReal ((2:ℝ)^a * (r n i)^a) := by
      refine sum_le_sum fun i _ => ?_
      have hp := (hr n i).1
      have hm := ENNReal.rpow_le_rpow (radius_width (z n i) (r n i)) ha.le
      rwa [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le] at hm
    _ ≤ _ := by
      rw [sum_coe_sort (s n) (fun i => ENNReal.ofReal ((2:ℝ)^a * (r n i)^a)),
        ←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
          mul_nonneg (by positivity) (Real.rpow_nonneg (hr n i).1.le _)),←mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) (hc n).le)

lemma compact_balls [Nonempty N] (hk : IsCompact Y)
    (ha : 0 < a) (hd : dimH Y < ENNReal.ofReal a) (hR : 0 < R) (ht : 0 < T) :
    ∃ (z : ℕ → N) (r : ℕ → ℝ) (s : Finset ℕ), (∀ i, 0 < r i ∧ r i ≤ R) ∧
      (Y ⊆ ⋃ i ∈ s, closedBall (z i) (r i)) ∧ ∑ i ∈ s, (r i)^a < T := by
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  obtain ⟨z,r,h,hr,hq⟩ := cheap_balls ha hR hd (ENNReal.ofReal_pos.mpr (half_pos ht))
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover _ (fun _ => isOpen_ball) h
  refine ⟨z,r,s,hr,hs.trans (Set.iUnion_mono (fun _ => Set.iUnion_mono
    (fun _ => ball_subset_closedBall))),?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff ht).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hr i).1.le _)]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (hr _).1.le ha.le]
  exact ((ENNReal.sum_le_tsum s).trans hq).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff ht).mpr (half_lt_self ht))

end FixedSlices

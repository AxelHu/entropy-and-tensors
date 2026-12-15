import SimilarityDimension.Dimensions

/-! A small Hausdorff exponent gives cheap covers by genuine open balls. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem cheap_balls [Nonempty E] {X : Set E} {b R : ℝ} (hb : 0 < b) (hR : 0 < R)
    (hx : dimH X < ENNReal.ofReal b) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (z : ℕ → E) (r : ℕ → ℝ), X ⊆ ⋃ n, ball (z n) (r n) ∧
      (∀ n, 0 < r n ∧ r n ≤ R) ∧ (∑' n, (ENNReal.ofReal (r n)) ^ b) ≤ ε := by
  rw [ENNReal.ofReal_eq_coe_nnreal hb.le] at hx
  have hz := hausdorffMeasure_of_dimH_lt hx
  rw [NNReal.coe_mk, hausdorffMeasure_apply] at hz
  let C := min ε ((ENNReal.ofReal R) ^ b)
  have hp : 0 < C := lt_min hε
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hR) ENNReal.ofReal_ne_top)
  have hh := ENNReal.half_pos hp.ne'
  rw [← hz] at hh
  have ht := lt_of_le_of_lt (le_iSup _ (1 : ℝ≥0∞)) hh
  have ht := lt_of_le_of_lt (le_iSup _ (zero_lt_one : (0:ℝ≥0∞) < 1)) ht
  obtain ⟨t,ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨htc,ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨htd,ht⟩ := iInf_lt_iff.mp ht
  have hsum : (∑' n, (ediam (t n)) ^ b) < C / 2 := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) ht
    by_cases h : (t n).Nonempty
    · exact le_iSup_of_le h le_rfl
    · rw [Set.not_nonempty_iff_eq_empty.mp h, ediam_empty, ENNReal.zero_rpow_of_pos hb]
      exact bot_le
  obtain ⟨δ,hδ,hδs⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos hp.ne').ne' ℕ
  let r (n : ℕ) := ((ediam (t n)) ^ b + δ n) ^ b⁻¹
  have hrt : (∑' n, (r n)^b) ≤ C := by
    simp only [r, ENNReal.rpow_inv_rpow hb.ne', ENNReal.tsum_add]
    simpa only [ENNReal.add_halves] using add_le_add hsum.le hδs.le
  have hle (n : ℕ) : r n ≤ ENNReal.ofReal R :=
    (ENNReal.rpow_le_rpow_iff hb).mp ((ENNReal.le_tsum (f := fun n => (r n) ^ b) n).trans
      (hrt.trans (min_le_right _ _)))
  have hfin (n : ℕ) : r n ≠ ∞ := (lt_of_le_of_lt (hle n) ENNReal.ofReal_lt_top).ne
  have hlt (n : ℕ) : ediam (t n) < r n := by
    rw [← ENNReal.rpow_lt_rpow_iff hb]
    dsimp [r]
    rw [ENNReal.rpow_inv_rpow hb.ne']
    exact ENNReal.lt_add_right (ENNReal.rpow_lt_top_of_nonneg hb.le
      ((htd n).trans_lt ENNReal.one_lt_top).ne).ne (hδ n).ne'
  let z (n : ℕ) := if h : (t n).Nonempty then h.choose else Classical.arbitrary E
  refine ⟨z, fun n => (r n).toReal, ?_, fun n => ⟨ENNReal.toReal_pos
    (lt_of_le_of_lt bot_le (hlt n)).ne' (hfin n),?_⟩,?_⟩
  · refine htc.trans (Set.iUnion_mono fun n y hy => ?_)
    rw [← Metric.eball_ofReal, ENNReal.ofReal_toReal (hfin n)]
    have hn : (t n).Nonempty := ⟨y,hy⟩
    have hz' : z n ∈ t n := by simpa only [z, dif_pos hn] using hn.choose_spec
    exact (edist_le_ediam_of_mem hy hz').trans_lt (hlt n)
  · simpa only [ENNReal.toReal_ofReal hR.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle n)
  · simp only [ENNReal.ofReal_toReal (hfin _)]
    exact hrt.trans (min_le_left _ _)

end SimilarityDimension

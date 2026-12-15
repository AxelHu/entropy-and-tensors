import SimilaritySlices.Erase
import SimilaritySlices.HeavyKeys

/-! Exact coincidence of a coarse label supplies a uniform estimate on every pullback. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open MeasureTheory Filter Topology
variable {Ω E : Type*} [Fintype Ω] [MeasurableSpace E] {μ : Measure E}
    {κ : Law Ω} {F : Ω → E → E} {U : Finset Ω}

open Real

lemma Balance.conditional {K : Type*}
    (h : Balance μ κ F) {L : ℝ} {k : Ω → K} {a : Ω}
    (ha : exp (-L) ≤ prob κ k (k a)) {S : Set E} (hs : MeasurableSet S)
    (he : ∀ u, k u = k a → F u ⁻¹' S = F a ⁻¹' S) :
    μ.real (F a ⁻¹' S) ≤ exp L * μ.real S := by
  have hh : prob κ k (k a) * μ.real (F a ⁻¹' S) ≤ μ.real S := by
    rw [h S hs, prob, mass, sum_mul, sum_filter, mean]
    refine sum_le_sum fun u _ => ?_
    split
    · rename_i hu
      rw [he u hu]
    · exact mul_nonneg (κ.nn _) (by positivity)
  rw [← mul_le_mul_iff_right₀ (exp_pos (-L)),←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul]
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans hh

variable [IsProbabilityMeasure μ]

theorem Balance.joint {K : Type*} (h : Balance μ κ F)
    (hf : ∀ a, Measurable (F a)) {L : ℝ} {k : Ω → K}
    (ha : ∀ a ∈ U, exp (-L) ≤ prob κ k (k a))
    {B C S X : Set E} (hb : MeasurableSet B) (hc : MeasurableSet C) (hs : MeasurableSet S)
    (he : ∀ u v, k u = k v → F u ⁻¹' S = F v ⁻¹' S)
    (hx : ∀ᵐ x ∂μ, x ∈ X)
    (ht : ∀ a ∈ U, ∀ x ∈ X, F a x ∈ B → ∀ y ∈ X, F a y ∈ C) :
    eraseLaw μ κ F U (B ∩ S) ≤ ENNReal.ofReal (μ.real C * exp L) * μ S := by
  rw [erase_apply hf (hb.inter hs), ← ofReal_measureReal (μ:=μ) (s:=S),
    ← ENNReal.ofReal_mul (by positivity), mul_assoc, h C hc, ← mean_right]
  apply ENNReal.ofReal_le_ofReal
  refine mean_mono κ fun a => ?_
  by_cases hu : a ∈ U
  · rw [if_pos hu]
    by_cases hz : ∃ x ∈ X, F a x ∈ B
    · obtain ⟨x,hx',hb'⟩ := hz
      have ho : μ (F a ⁻¹' C) = 1 := by
        rw [← measure_univ (μ:=μ)]
        refine measure_congr ?_
        filter_upwards [hx] with y hy
        exact propext ⟨fun _ => trivial,fun _ => ht a hu x hx' hb' y hy⟩
      have he' : μ.real (F a ⁻¹' C) = 1 := by rw [measureReal_def,ho,ENNReal.toReal_one]
      rw [he',one_mul]
      exact (measureReal_mono (μ:=μ) (Set.preimage_mono (f:=F a) (Set.inter_subset_right (s:=B) (t:=S)))).trans
        (h.conditional (ha a hu) hs (fun u => he u a))
    · have hz' : μ (F a ⁻¹' (B ∩ S)) = 0 := by
        refine le_antisymm (le_trans (measure_mono_ae (t:=∅) ?_) measure_empty.le) bot_le
        filter_upwards [hx] with y hy ht'
        exact hz ⟨y,hy,ht'.1⟩
      rw [measureReal_def,hz',ENNReal.toReal_zero]
      positivity
  · rw [if_neg hu]; positivity

end SimilarityDimension

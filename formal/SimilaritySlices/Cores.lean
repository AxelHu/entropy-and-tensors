import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import SimilarityDimension.Tubes

/-! Simultaneous domination at all late indices by deleting a summable family of errors. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open MeasureTheory Filter Topology
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

theorem ae_of_cores {P : E → Prop} (ν : ℕ → Measure E) (h : ∀ i, ν i ≤ μ)
    {f : ℕ → ℝ} (hf : Summable f) (hn : ∀ i, 0 ≤ f i)
    (hl : ∀ i, (μ - ν i) Set.univ ≤ ENNReal.ofReal (f i))
    (hP : ∀ ξ : Measure E, ξ ≤ μ → (∀ᶠ i in atTop, ξ ≤ ν i) → ∀ᵐ x ∂ξ, P x) :
    ∀ᵐ x ∂μ, P x := by
  rw [ae_iff]
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_sum_nat_add f)
  rw [ENNReal.ofReal_zero] at hlim
  refine le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)) bot_le
  let δ := Measure.sum (fun i => μ - ν (i+n))
  let τ := μ ⊓ δ
  have ht : τ ≤ μ := inf_le_left
  haveI := isFiniteMeasure_of_le μ ht
  have hξ : ∀ᶠ i in atTop, μ - τ ≤ ν i := by
    filter_upwards [eventually_ge_atTop n] with i hi
    have hi' : μ - ν i ≤ τ := by
      refine le_inf Measure.sub_le ?_
      have hh := Measure.le_sum (fun j => μ - ν (j+n)) (i-n)
      rw [Nat.sub_add_cancel hi] at hh
      exact hh
    haveI := isFiniteMeasure_of_le μ (h i)
    refine Measure.sub_le_of_le_add ?_
    rw [add_comm,←Measure.sub_add_cancel_of_le (h i)]
    exact add_le_add_left hi' _
  have hp := ae_iff.mp (hP _ Measure.sub_le hξ)
  calc
    _ = (μ - τ + τ) {x | ¬P x} := by rw [Measure.sub_add_cancel_of_le ht]
    _ ≤ δ Set.univ := by
      rw [Measure.add_apply,hp,zero_add]
      exact (measure_mono (Set.subset_univ _)).trans ((show τ ≤ δ from inf_le_right) _)
    _ ≤ _ := by
      change δ Set.univ ≤ ENNReal.ofReal (∑' i, f (i+n))
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => hn _) ((summable_nat_add_iff n).mpr hf)]
      rw [show δ = Measure.sum (fun i => μ - ν (i+n)) from rfl,
        Measure.sum_apply _ MeasurableSet.univ]
      exact ENNReal.tsum_le_tsum fun _ => hl _

end SimilarityDimension

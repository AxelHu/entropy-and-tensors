import SimilaritySlices.Roll
import SimilaritySlices.Cores

/-! Finite conditional laws, after erasing entire cylinders. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open MeasureTheory Filter Topology
variable {Ω E : Type*} [Fintype Ω] [MeasurableSpace E] {μ : Measure E}
    {κ : Law Ω} {F : Ω → E → E} {U : Finset Ω}

def eraseLaw (μ : Measure E) (κ : Law Ω) (F : Ω → E → E) (U : Finset Ω) : Measure E :=
  Measure.sum (fun a => ENNReal.ofReal (κ.p a) •
    (if a ∈ U then μ.map (F a) else (0 : Measure E)))

variable [IsProbabilityMeasure μ]

lemma erase_apply (hf : ∀ a, Measurable (F a)) {S : Set E} (hs : MeasurableSet S) :
    eraseLaw μ κ F U S = ENNReal.ofReal
      (mean κ fun a => if a ∈ U then μ.real (F a ⁻¹' S) else 0) := by
  rw [eraseLaw,Measure.sum_apply _ hs,tsum_fintype,mean,ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun a _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (κ.nn a)]
    by_cases ha : a ∈ U
    · rw [if_pos ha,if_pos ha,Measure.map_apply (hf a) hs, ofReal_measureReal]
    · simp [ha]
  · intro a _
    exact mul_nonneg (κ.nn a) (by split <;> positivity)

theorem Balance.erase_le (h : Balance μ κ F) (hf : ∀ a, Measurable (F a)) (U : Finset Ω) :
    eraseLaw μ κ F U ≤ μ := by
  refine Measure.le_iff.mpr fun S hs => ?_
  rw [erase_apply hf hs,← ofReal_measureReal (μ:=μ) (s:=S), h S hs]
  exact ENNReal.ofReal_le_ofReal (mean_mono _ fun a => by split <;> simp)

theorem Balance.erase_loss (h : Balance μ κ F) (hf : ∀ a, Measurable (F a)) (U : Finset Ω) :
    (μ - eraseLaw μ κ F U) Set.univ ≤ ENNReal.ofReal (lost κ U) := by
  have hh := h.erase_le hf U
  haveI := isFiniteMeasure_of_le μ hh
  rw [Measure.sub_apply MeasurableSet.univ hh, tsub_le_iff_right, erase_apply hf MeasurableSet.univ,
    measure_univ, ← ENNReal.ofReal_add]
  · have he : lost κ U + mean κ (fun a => if a ∈ U then μ.real (F a ⁻¹' Set.univ) else 0) = 1 := by
      simp only [Set.preimage_univ,probReal_univ,mean,mul_ite,mul_one,mul_zero,
        ←Finset.sum_filter,lost,mass]
      rw [show (univ.filter fun a => a ∈ U) = U by ext; simp, add_comm, Finset.sum_add_sum_compl]
      exact κ.total
    rw [he, ENNReal.ofReal_one]
  · exact Finset.sum_nonneg fun a _ => κ.nn _
  · exact mean_nn _ fun a => by split <;> positivity

end SimilarityDimension

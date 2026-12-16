import SlopeClouds.Conclusion
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

open MeasureTheory

lemma arc_obstruction {f : ℝ → ℝ}
    (hi : ∀ v ∈ Set.Ioo (0:ℝ) 1, (1:ℝ)/2 < f v)
    (lo : ∀ v ∈ Set.Ioo (4:ℝ) 5, f v = 1/2)
    (μ : Measure ℝ) (hμ : 0 < μ (Set.Ioo 0 1)) (hμ' : 0 < μ (Set.Ioo 4 5)) :
    ¬ ∃ a : ℝ, ∀ᵐ v ∂μ, f v = a := by
  rintro ⟨a,ha⟩
  rw [ae_iff] at ha
  rcases le_or_gt a (1/2) with h|h
  · apply hμ.ne'
    exact measure_mono_null (fun v hv h' => (hi v hv).not_ge (le_trans (le_of_eq h') h)) ha
  · apply hμ'.ne'
    exact measure_mono_null (fun v hv h' => h.ne ((lo v hv).symm.trans h')) ha

lemma obstruction {f : ℝ → ℝ}
    (hi : ∀ v ∈ Set.Ioo (0:ℝ) 1, (1:ℝ)/2 < f v)
    (lo : ∀ v ∈ Set.Ioo (4:ℝ) 5, f v = 1/2) :
    ¬ ∃ a : ℝ, ∀ᵐ v ∂volume, f v = a :=
  arc_obstruction hi lo volume (by rw [Real.volume_Ioo];norm_num)
    (by rw [Real.volume_Ioo];norm_num)

lemma no_ae_spectrum {θ : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    ¬ ∃ a : ℝ, ∀ᵐ v ∂volume, spectrum (imageAt v) θ = a :=
  obstruction (fun _ h => spectrum_good h hθ) (fun _ h => spectrum_far h.1.le hθ)

lemma no_ae_quasi : ¬ ∃ a : ℝ, ∀ᵐ v ∂volume, quasi (imageAt v) = a :=
  obstruction (fun _ h => by rw [quasi_good h];norm_num)
    (fun _ h => quasi_far h.1.le)

end SlopeClouds

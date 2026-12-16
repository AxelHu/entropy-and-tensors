import SlopeClouds.Projection

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

open MeasureTheory

theorem projection_failure :
    ∃ X : Set Plane, X.Nonempty ∧ IsCompact X ∧
      (∀ x ∈ X, ∀ y ∈ X, |x 0-y 0| ≤ 2*|x 1-y 1|) ∧
      (∀ v : ℝ, Tendsto (gap (direction v '' X)) (𝓝[>] 0) (𝓝 (quasi (direction v '' X)))) ∧
      (∀ v ∈ Set.Ioo (0:ℝ) 1, quasi (direction v '' X) = 1 ∧
        ∀ θ ∈ Set.Ioo (0:ℝ) 1, lower θ ≤ spectrum (direction v '' X) θ ∧
          1/2 < spectrum (direction v '' X) θ ∧ (6/7 ≤ θ → spectrum (direction v '' X) θ = 1)) ∧
      (∀ v : ℝ, 4 ≤ v → quasi (direction v '' X) = 1/2 ∧
        ∀ θ ∈ Set.Ioo (0:ℝ) 1, spectrum (direction v '' X) θ = 1/2) ∧
      (∀ θ ∈ Set.Ioo (0:ℝ) 1, ¬ ∃ s : ℝ, ∀ᵐ v ∂volume, spectrum (direction v '' X) θ = s) ∧
      (¬ ∃ s : ℝ, ∀ᵐ v ∂volume, quasi (direction v '' X) = s) ∧
      (∀ μ : Measure ℝ, 0 < μ (Set.Ioo 0 1) → 0 < μ (Set.Ioo 4 5) →
        (∀ θ ∈ Set.Ioo (0:ℝ) 1, ¬ ∃ s : ℝ, ∀ᵐ v ∂μ, spectrum (direction v '' X) θ = s) ∧
        (¬ ∃ s : ℝ, ∀ᵐ v ∂μ, quasi (direction v '' X) = s)) := by
  refine ⟨K,⟨0,K_zero⟩,K_compact,fun _ hx _ hy => K_lip hx hy,fun _ => quasi_limit _,
    fun _ hv => ⟨quasi_good hv, fun _ hθ =>
      ⟨spectrum_lower hv hθ,spectrum_good hv hθ,spectrum_full hv hθ⟩⟩,
    fun _ hv => ⟨quasi_far hv,fun _ hθ => spectrum_far hv hθ⟩,
    fun _ hθ => no_ae_spectrum hθ,no_ae_quasi,?_⟩
  intro μ h h'
  constructor
  · intro θ hθ
    exact arc_obstruction (fun _ hv => spectrum_good hv hθ) (fun _ hv => spectrum_far hv.1.le hθ)
      μ h h'
  · apply arc_obstruction _ _ μ h h'
    · intro v hv
      change 1/2 < quasi (imageAt v)
      rw [quasi_good hv]
      norm_num
    · exact fun _ hv => quasi_far hv.1.le

end SlopeClouds

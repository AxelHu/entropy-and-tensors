import Anticipation.Separation

/-! The compact counterexample. The upper implication is read as a statement on finite upper dimension. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

open Metric MeasureTheory

theorem both_gaps (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : μ.support = K) (p : ∃ s, MHigh μ s) :
    lowerRate μ < lower K ∧ upper K < upperRate μ := by
  rw [lower_K,upper_K]
  exact ⟨lower_strict h.subset (h.symm ▸ inhabited_K),upper_strict h p⟩

theorem nonattainment :
    ∃ F : Set ℝ, IsCompact F ∧ F.Nonempty ∧ lower F = 1/4 ∧ upper F = 1/4 ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ.support.Nonempty → μ.support ⊆ F →
        lowerRate μ < lower F) ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ.support = F →
        (∃ s, MHigh μ s) → upper F < upperRate μ) := by
  refine ⟨K,compact_K,inhabited_K,lower_K,upper_K,?_,?_⟩
  · intro μ _ hn h
    rw [lower_K]
    exact lower_strict h hn
  · intro μ _ h p
    exact (both_gaps μ h p).2

theorem question_17_2_1 :
    ∃ F : Set ℝ, IsCompact F ∧ F.Nonempty ∧ lower F = 1/4 ∧
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ.support = F → lowerRate μ < lower F := by
  obtain ⟨F,hf,hp,h,_,a,_⟩ := nonattainment
  exact ⟨F,hf,hp,h,fun μ _ g => a μ (g.symm ▸ hp) g.subset⟩

end Anticipation

import Anticipation

/-!
An independent interface to the compact counterexample.
Every definition in the statement is given below using Mathlib alone.
Radii are positive and at most one. Covering balls may be centred anywhere.
The lower comparison is required only at points of the actual support.
-/

open Metric MeasureTheory
namespace ClosedBallComparisons

def covered (A : Set ℝ) (r : ℝ) (S : Finset ℝ) :=
  ∀ p ∈ A, ∃ y ∈ S, dist p y ≤ r

noncomputable def lowerDimension (F : Set ℝ) := sSup {s : ℝ | 0 ≤ s ∧
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ F, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
    ∀ S : Finset ℝ, covered (F ∩ closedBall x R) r S → (R/r)^s ≤ C * S.card}

noncomputable def assouadDimension (F : Set ℝ) := sInf {s : ℝ | 0 ≤ s ∧
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ F, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
    ∃ S : Finset ℝ, covered (F ∩ closedBall x R) r S ∧ S.card ≤ C * (R/r)^s}

noncomputable def lowerMeasure (μ : Measure ℝ) := sSup {s : ℝ | 0 ≤ s ∧
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ μ.support, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
    (R/r)^s * μ.real (closedBall x r) ≤ C * μ.real (closedBall x R)}

def upperExponents (μ : Measure ℝ) := {s : ℝ | 0 ≤ s ∧
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ μ.support, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
    μ.real (closedBall x R) ≤ C * (R/r)^s * μ.real (closedBall x r)}

theorem lower_nonattainment :
    ∃ F : Set ℝ, IsCompact F ∧ F.Nonempty ∧ lowerDimension F = 1/4 ∧
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ.support = F →
        lowerMeasure μ < lowerDimension F :=
  Anticipation.question_17_2_1

theorem simultaneous_nonattainment :
    ∃ F : Set ℝ, IsCompact F ∧ F.Nonempty ∧ lowerDimension F = 1/4 ∧
      assouadDimension F = 1/4 ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ.support.Nonempty → μ.support ⊆ F →
        lowerMeasure μ < lowerDimension F) ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ.support = F →
        (upperExponents μ).Nonempty → assouadDimension F < sInf (upperExponents μ)) :=
  Anticipation.nonattainment

#print axioms lower_nonattainment
#print axioms simultaneous_nonattainment

end ClosedBallComparisons

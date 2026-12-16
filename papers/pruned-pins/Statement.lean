import PrunedPins

/-!
Independent interface for Fraser's updated Question 17.9.3.
Only Mathlib types and notation occur in the definitions and statement.
Covering balls may have arbitrary centres in the ambient metric space.
All sets in use are bounded Euclidean sets and admit some exponent.
-/

namespace PinnedDistanceCounterexample
open Metric

noncomputable def upperDimension {X : Type*} [MetricSpace X] (E : Set X) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ∃ C : ℝ, 0 < C ∧
    ∀ x ∈ E, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
      ∃ S : Finset X, (∀ y ∈ E ∩ closedBall x R, ∃ z ∈ S, dist y z ≤ r) ∧
        S.card ≤ C * (R/r)^s}

theorem no_full_pin :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)), E.Nonempty ∧ IsCompact E ∧ E.Countable ∧
      3/2 ≤ upperDimension E ∧
      ∀ x ∈ E, upperDimension ((fun y => dist x y) '' E) < 1 :=
  PrunedPins.question_17_9_3

#print axioms no_full_pin

end PinnedDistanceCounterexample

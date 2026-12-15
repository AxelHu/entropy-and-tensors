import DiagonalDimension.Mass
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A finite weighted overlap inequality for an arbitrary probability measure. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

lemma average_events {Ω X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (U : Finset Ω) (p : Ω → ℝ) (E : Ω → Set X)
    (hm : ∀ w ∈ U, MeasurableSet (E w)) {C : ℝ}
    (hh : ∀ x, (∑ w ∈ U, if x ∈ E w then p w else 0) ≤ C) :
    (∑ w ∈ U, ν.real (E w) * p w) ≤ C := by
  let f (w : Ω) := (E w).indicator fun _ => p w
  have hi (w : Ω) (hw : w ∈ U) : Integrable (f w) ν :=
    (integrable_const _).indicator (hm w hw)
  have he : ∑ w ∈ U, ν.real (E w) * p w = ∫ x, ∑ w ∈ U, f w x ∂ν := by
    rw [integral_finset_sum U hi]
    exact sum_congr rfl fun w hw => (integral_indicator_const _ (hm w hw)).symm
  rw [he]
  refine (integral_mono (integrable_finset_sum _ hi) (integrable_const C) ?_).trans_eq ?_
  · intro x
    exact hh x
  · rw [integral_const,probReal_univ,one_smul]

lemma tiny_union {Ω X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (U : Finset Ω) (E : Ω → Set X) {C : ℝ}
    (hh : ∀ w ∈ U, ν.real (E w) ≤ C) :
    ν.real (⋃ w ∈ U, E w) ≤ U.card * C :=
  (measureReal_biUnion_finset_le U E).trans ((sum_le_sum hh).trans_eq (by
    rw [sum_const,nsmul_eq_mul]))

end DiagonalDimension

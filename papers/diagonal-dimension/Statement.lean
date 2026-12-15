import DiagonalDimension

/-!
Standalone statement of the measure corollary, using only standard types and
operations in the statement itself. No strict-positivity assumption on individual
weights. Coordinates are numbered in increasing order of their exponents.

Run after building DiagonalDimension:
  lake env lean -t0 -DwarningAsError=true papers/diagonal-dimension/Statement.lean
-/
open Finset MeasureTheory Filter Topology
open scoped Classical

theorem diagonal_measure_nonhomogeneous
    {A I : Type*} [Fintype A] [Fintype I] [LinearOrder I]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (r b : A → I → ℝ) (hu : ∀ a i, 0 < |r a i|) (hc : ∀ a i, |r a i| < 1)
    (ho : ∀ i, Function.Injective (fun (w : List A) (z : ℝ) =>
      w.foldr (fun a t => b a i + r a i * t) z))
    (hm : StrictMono (fun i => ∑ a, p a * (-Real.log |r a i|)))
    (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν]
    (hv : ν = ∑ a, ENNReal.ofReal (p a) • ν.map (fun x => b a + r a * x)) :
    let d := (Fintype.card I : ℝ)
    let h := ∑ a, p a * (-Real.log (p a))
    let χ := fun i => ∑ a, p a * (-Real.log |r a i|)
    let over := univ.filter fun i => h < ∑ j ∈ univ.filter (· ≤ i), χ j
    let L := if he : over.Nonempty then
        let i := over.min' he
        let before := univ.filter (· < i)
        before.card + (h - ∑ j ∈ before, χ j) / χ i
      else d * h / ∑ j, χ j
    let δ := min d L
    (∀ᵐ z ∂ν, Tendsto
      (fun s => Real.log (ν.real {x | (∑ i, (x i - z i)^2) ≤ s^2}) / Real.log s)
      (𝓝[>] 0) (𝓝 δ)) ∧
    IsLeast {u | ∃ T : Set (I → ℝ), MeasurableSet T ∧ ν Tᶜ = 0 ∧ u = dimH T}
      (ENNReal.ofReal δ) := by
  exact DiagonalDimension.rapaport_nonhomogeneous ⟨p,hp,ht⟩ r b hu hc
    (fun _ i _ _ e => List.ofFn_injective (ho i e)) hm ν
    (by rw [Measure.sum_fintype]; exact hv)

#print axioms diagonal_measure_nonhomogeneous

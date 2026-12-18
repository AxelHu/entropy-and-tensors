import PlaneDiameter

/-! Independent statement of the exact remaining finite condition for
Finch #95. No numerical results beyond their acceptance are assumed. -/
open PlaneDiameter PlaneDiameter.UpperCases PlaneDiameter.UpperGridData
open PlaneDiameter.UpperFastCheck PlaneDiameter.UpperGlobal

example : checkedCases.length = 292 := num_cases

example
    (h : ∀ r ∈ checkedCases, ∃ z, fastCheck r.n
      (gridCoords r.n (gridWidth r.n) (sortedTriple r.a r.b r.c)) z = true) :
    Tables := tables_from_fast_cases h

example
    (h : ∀ r ∈ checkedCases, ∃ z ds, PlaneDiameter.UpperDistanceCert.certCheck r.n
      (gridCoords r.n (gridWidth r.n) (sortedTriple r.a r.b r.c)) z ds = true) :
    Tables := by
  apply tables_from_cases
  intro r hr
  obtain ⟨z,ds,hz⟩ := h r hr
  exact ⟨z,PlaneDiameter.UpperDistanceCert.certCheck_sound hz⟩

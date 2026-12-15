import PlanarStar

/-! Pure mathlib interfaces. No proof imports this file.
The comparison point ranges over the whole Euclidean space. -/
open MeasureTheory Metric Module Real
namespace InputCenters

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Exactly which constants work on all ordinary finite sets? -/
theorem optimal (hd : 2 ≤ finrank ℝ E) (u : sphere (0:E) 1) (c : ℝ) :
    (∀ n : ℕ, 1 < n → ∀ x : Fin n → E, Function.Injective x →
      ∀ y : E, ∃ i, ∑ j, dist (x j) (x i) ≤ c * ∑ j, dist (x j) y) ↔
    (∫ v : sphere (0:E) 1, dist (u:E) (v:E)
        ∂(((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere)) ≤ c := by
  simp only [dist_eq_norm]
  exact (PlanarStar.sharp_constant E hd c).trans (by rw [←StarRatio.chord_average E u];rfl)

/-- The plane, with the constant evaluated. -/
theorem two (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2) (c : ℝ) :
    (∀ n : ℕ, 1 < n → ∀ x : Fin n → E, Function.Injective x →
      ∀ y : E, ∃ i, ∑ j, dist (x j) (x i) ≤ c * ∑ j, dist (x j) y) ↔
    4/π ≤ c := by
  simpa only [dist_eq_norm] using PlanarStar.planar_constant hd c

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- A quantitative planar gain depending on the relative masses. -/
theorem weighted [Nonempty ι] (hd : finrank ℝ E = 2)
    (x : ι → E) (m : ι → ℝ) (hm : ∀ i, 0 < m i) (y : E) :
    ∃ i, ∑ j, m j * dist (x j) (x i) ≤
      (4/π - (∑ i, ((∑ j,m j)⁻¹ * m i)^2)^2/20000) *
        ∑ j, m j * dist (x j) y := by
  simp only [dist_eq_norm]
  exact PlanarStar.planar_gain hd x m y hm

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- The planar finite-cardinality estimate. The sites need not be distinct. -/
theorem weighted_card [Nonempty ι] (hd : finrank ℝ E = 2)
    (x : ι → E) (m : ι → ℝ) (hm : ∀ i, 0 < m i) (y : E) :
    ∃ i, ∑ j, m j * dist (x j) (x i) ≤
      (4/π - 1/(20000*(Fintype.card ι:ℝ)^2)) *
        ∑ j, m j * dist (x j) y := by
  simp only [dist_eq_norm]
  exact PlanarStar.planar_finite hd x m y hm

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- Matching lower examples up to constant factors in the deficit. -/
theorem regular_exact (hd : finrank ℝ E = 2) {n : ℕ} (hn : 0 < n) :
    ∃ x : Fin n → E, Function.Injective x ∧ (∀ j, ‖x j‖ = 1) ∧
      ∀ i, (∑ j, dist (x j) (x i)) = 2*cot (π/(2*n)) := by
  simpa only [dist_eq_norm] using PlanarStar.polygon hd hn

#print axioms optimal
#print axioms two
#print axioms weighted
#print axioms weighted_card
#print axioms regular_exact

end InputCenters

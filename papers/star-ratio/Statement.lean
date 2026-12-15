import StarRatio

/-! Pure mathlib interfaces. No proof imports this file.
The comparison point ranges over the whole Euclidean space. -/
open MeasureTheory Metric Module
namespace InputCenters

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Exactly which constants work on all ordinary finite sets? -/
theorem optimal (hd : 3 ≤ finrank ℝ E) (u : sphere (0:E) 1) (c : ℝ) :
    (∀ n : ℕ, 1 < n → ∀ x : Fin n → E, Function.Injective x →
      ∀ y : E, ∃ i, ∑ j, dist (x j) (x i) ≤ c * ∑ j, dist (x j) y) ↔
    (∫ v : sphere (0:E) 1, dist (u:E) (v:E)
        ∂(((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere)) ≤ c := by
  simp only [dist_eq_norm]
  exact (StarRatio.sharp_constant E hd c).trans (by rw [←StarRatio.chord_average E u];rfl)

/-- Three-dimensional specialization, with no normalization conventions left. -/
theorem three (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E = 3) (c : ℝ) :
    (∀ n : ℕ, 1 < n → ∀ x : Fin n → E, Function.Injective x →
      ∀ y : E, ∃ i, ∑ j, dist (x j) (x i) ≤ c * ∑ j, dist (x j) y) ↔
    4/3 ≤ c := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℝ E)
  simpa only [dist_eq_norm,StarRatio.chord_three E hd] using StarRatio.sharp_constant E hd.ge c

/-- A finite-support gain, for any positive masses and any comparison point. -/
theorem weighted [Nonempty ι] (hd : 3 ≤ finrank ℝ E) (u : sphere (0:E) 1)
    (x : ι → E) (m : ι → ℝ) (hm : ∀ i, 0 < m i) (y : E)
    (L : ℕ) (hp : 0 < L) (hL : 2*Fintype.card ι ≤ L^(finrank ℝ E-1)) :
    ∃ i, ∑ j, m j*dist (x j) (x i) ≤
      ((∫ v : sphere (0:E) 1, dist (u:E) (v:E)
        ∂(((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere)) -
        1/(6144*(finrank ℝ E:ℝ)*L*Fintype.card ι)) *
        ∑ j, m j*dist (x j) y := by
  simp only [dist_eq_norm]
  have h := StarRatio.finite_gap hd x m y hm hp hL
  rw [←StarRatio.chord_average E u] at h
  exact h

#print axioms optimal
#print axioms three
#print axioms weighted
end InputCenters

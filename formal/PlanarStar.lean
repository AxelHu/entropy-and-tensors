import PlanarStar.CircleMean
import StarRatio

/-! Sharp star--Steiner comparison in every Euclidean dimension at least two.
The new planar theorem also gives a quantitative gain depending on the masses. -/
open MeasureTheory Metric Module Finset
noncomputable section
namespace PlanarStar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000

variable (E) in
theorem sharp_constant (hd : 2 ≤ finrank ℝ E) (c : ℝ) :
    (∀ n : ℕ, 1 < n → ∀ x : Fin n → E, Function.Injective x →
      ∀ y : E, ∃ i, ∑ j, ‖x j-x i‖ ≤ c * ∑ j, ‖x j-y‖) ↔ StarRatio.chord E ≤ c := by
  rcases eq_or_lt_of_le hd with h|h
  · rw [chord_plane h.symm]
    exact planar_constant h.symm c
  · exact StarRatio.sharp_constant E h c

theorem all_upper {ι : Type*} [Fintype ι] [Nonempty ι] (hd : 2 ≤ finrank ℝ E)
    (x : ι → E) (m : ι → ℝ) (y : E) (hm : ∀ i, 0 < m i) :
    ∃ i, StarRatio.cost x m (x i) ≤ StarRatio.chord E * StarRatio.cost x m y := by
  rcases eq_or_lt_of_le hd with h|h
  · rw [chord_plane h.symm]
    exact planar_upper h.symm x m y hm
  · exact StarRatio.star_upper h x m y hm

end PlanarStar

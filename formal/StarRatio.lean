import StarRatio.Finite
import StarRatio.Sharp

/-! Sharp star--Steiner comparison in dimensions three and higher.
The universal constant is exactly the average chord. The equality
of upper and lower limits here does not use spherical design existence. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000

variable (E) in
theorem sharp_constant (hd : 3 ≤ finrank ℝ E) (c : ℝ) :
    (∀ n : ℕ, 1 < n → ∀ x : Fin n → E, Function.Injective x →
      ∀ y : E, ∃ i, ∑ j, ‖x j-x i‖ ≤ c * ∑ j, ‖x j-y‖) ↔ chord E ≤ c := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨n,hn,x,hx,_,he⟩ := star_lower E hd hc
    obtain ⟨i,hi⟩ := h n hn x hx 0
    simp only [sub_zero] at hi
    exact (he i).not_ge hi
  · intro hc n hn x _ y
    haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    obtain ⟨i,hi⟩ := unweighted_upper hd x y
    exact ⟨i,hi.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => norm_nonneg _))⟩

end StarRatio

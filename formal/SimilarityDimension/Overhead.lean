import SimilarityDimension.Thin
import DiagonalDimension.SmallTerms

/-! Discarding bounded scalar-count fees by long repetition. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Filter Topology

theorem repeats (m n : ℕ) (a b c d : ℝ) (h : ∀ k : ℕ, (k:ℝ)*a ≤
    c * Real.log ((↑(n+k*m):ℝ)+1) + ((↑(n+k*m):ℝ)*b + d)) : a ≤ m*b := by
  by_cases hm : m = 0
  · subst m
    by_contra! hh
    rw [Nat.cast_zero,zero_mul] at hh
    obtain ⟨k,hk⟩ := (small_fixed (c * Real.log ((n:ℝ)+1) + (n*b+d)) hh).exists
    have he := h k
    simp only [mul_zero,add_zero] at he
    linarith
  by_contra! hh
  let ε : ℝ := (a-m*b)/(m+1)
  have hp : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  have ht : Tendsto (fun k : ℕ => n+k*m) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_left (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hm)))
      tendsto_id
  obtain ⟨k,hk,he⟩ := ((ht.eventually (log_small c hp)).and
    (small_fixed (d+n*b+ε*n) hp)).exists
  have hz := h k
  push_cast at hz hk
  have he' := div_mul_cancel₀ (a-m*b) (show (m:ℝ)+1 ≠ 0 by positivity)
  change ε * ((m:ℝ) + 1) = _ at he'
  linarith [congrArg (fun x : ℝ => k*x) he']

end SimilarityDimension

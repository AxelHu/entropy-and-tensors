import SimilarityDimension.DenseBall
import DiagonalDimension.Squares

/-! The lower local exponent is at least the natural entropy dimension, without any nondegeneracy hypothesis. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Metric MeasureTheory Filter Topology
variable [MeasurableSpace E] [BorelSpace E]

open Real

theorem lower_square {a d : ℝ} (ha : a < D.dim) (hd : 0 < d) :
    ∀ᵐ z ∂D.measure, ∀ᶠ n : ℕ in atTop,
      D.measure.real (ball z (exp (-(n^2*d)))) ≤ exp (-(n^2*(a*d))) := by
  obtain ⟨k,hk,hk'⟩ := exists_between ha
  obtain ⟨c,C,hc,_,hh⟩ := D.ambient_good hk'
  let S (n : ℕ) := {z | exp (-(n*(a*d))) < D.measure.real (ball z (exp (-(n*d))))}
  let M := exp (c*D.inflate)+exp (C+k*D.inflate)
  let v := max (-c*d) ((a-k)*d)
  have hv : v < 0 := max_lt (mul_neg_of_neg_of_pos (by linarith) hd)
    (mul_neg_of_neg_of_pos (by linarith) hd)
  have hp : ∀ n : ℕ, 0 < n → D.measure.real (S n) ≤ (0:ℝ)/n+M*exp (n*v) := by
    intro n _
    obtain ⟨m,hm⟩ := exists_nat_ge (n*d/D.low)
    have ht := (div_le_iff₀ D.low_pos).mp hm
    let u := n*d-D.inflate
    have he : Piece (D.law m) D.B (exp (-u)) (exp (C-k*u)) (exp (-c*u)) := by
      rcases le_total u 0 with hu|hu
      · refine ⟨fun _ => False,?_,fun _ => ?_⟩
        · simpa using one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le) hu)
        · simpa using (exp_pos (C-k*u)).le
      have hi : 0 ≤ D.inflate := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
      rw [show D.B (n:=m) = D.shadowB ⊥ from funext (fun x => (shadow_bot _).symm)]
      exact hh ⊥ (Set.mem_singleton _) m u hu (by unfold u;linarith)
    refine (D.dense_centres ht he (n*(a*d))).trans ?_
    rw [zero_div,zero_add,show M = _ from rfl,add_mul,←exp_add,←exp_add,←exp_add]
    apply add_le_add
    · apply exp_le_exp.mpr
      unfold u
      linarith only [mul_le_mul_of_nonneg_left (le_max_left (-c*d) ((a-k)*d)) (Nat.cast_nonneg (α:=ℝ) n)]
    · apply exp_le_exp.mpr
      unfold u
      linarith only [mul_le_mul_of_nonneg_left (le_max_right (-c*d) ((a-k)*d)) (Nat.cast_nonneg (α:=ℝ) n)]
  filter_upwards [over_squares D.measure S 0 M v (by unfold M;positivity) hv hp] with z hz
  filter_upwards [hz] with n hn
  simpa only [S,Set.mem_setOf,Nat.cast_pow,not_lt] using hn


end SIFS

end SimilarityDimension

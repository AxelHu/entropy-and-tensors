import SimilaritySlices.Joint
import SimilaritySlices.Prefix

/-! One small ambient ball controls the mass in every projected event at once. -/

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
open Submodule
variable (V : Submodule ℝ E) (h : D.Stable V)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma hits {X : Set E} (hc : IsCompact X) (w : W (W A m) n) {t : ℝ} (ht : t ≤ D.dur w)
    {x z u v : E} (hx : x ∈ ball z (exp (-t))) (hu : u ∈ X)
    (hz : roll D.F w u ∈ ball z (exp (-t))) (hv : v ∈ X) :
    roll D.F w v ∈ ball x ((diam X + 2) * exp (-t)) := by
  have hw : dist (roll D.F w v) (roll D.F w u) ≤ exp (-t) * diam X := by
    rw [D.roll_dist]
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg ht)) (dist_le_diam_of_mem hc.isBounded hv hu)
      dist_nonneg (exp_pos _).le
  have hzx : dist z x < exp (-t) := by rw [dist_comm]; exact hx
  refine mem_ball.mpr ?_
  linarith only [hw,hzx,mem_ball.mp hz,dist_triangle (roll D.F w v) (roll D.F w u) z,
    dist_triangle (roll D.F w v) z x]

theorem joint_ball {X : Set E} (hc : IsCompact X) (he : ∀ᵐ x ∂D.measure, x ∈ X)
    {U : Finset (W (W A m) n)} {t L : ℝ} (ht : ∀ w ∈ U, t ≤ D.dur w)
    (hL : ∀ w ∈ U, exp (-L) ≤ prob (words (D.law m) n) (seriesKey (D.down V h).F)
      (seriesKey (D.down V h).F w)) {x z : E} (hx : x ∈ ball z (exp (-t)))
    (S : Set Vᗮ) (hs : MeasurableSet S) :
    eraseLaw D.measure (words (D.law m) n) (roll D.F) U
      (ball z (exp (-t)) ∩ out V ⁻¹' S) ≤
      ENNReal.ofReal (D.measure.real (ball x ((diam X + 2) * exp (-t))) * exp L) *
      D.measure (out V ⁻¹' S) :=
  (D.block_balance m n).joint (roll_meas D.F_meas) hL isOpen_ball.measurableSet
    isOpen_ball.measurableSet ((out V).continuous.measurable hs)
    (fun u v => D.equal_preimages V h u v S) he
    (fun w hw _ hu hz _ hv => D.hits hc w (ht w hw) hx hu hz hv)


end SIFS

end SimilarityDimension

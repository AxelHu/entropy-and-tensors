import DiagonalDimension.Dilate
import DiagonalDimension.Diagonal

/-! The pointwise formula also holds with closed Euclidean balls. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

variable [Fintype I]

/-- A closed Euclidean ball, written in the original coordinate type. -/
def roundBall (z : I → ℝ) (r : ℝ) : Set (I → ℝ) :=
  {x | (∑ i, (x i - z i)^2) ≤ r^2}

omit [Fintype A] in
lemma round_compare (z : I → ℝ) (r : ℝ) (hr : 0 < r) :
    ball z ((1/((Fintype.card I:ℝ)+1))*r) ⊆ roundBall z r ∧
    roundBall z r ⊆ ball z (2*r) := by
  let k := (Fintype.card I:ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  constructor
  · intro x hx
    have hh (i : I) : (x i - z i)^2 ≤ ((1/(k+1))*r)^2 := by
      rw [←sq_abs]
      have hl := (dist_le_pi_dist x z i).trans (mem_ball.mp hx).le
      rw [Real.dist_eq] at hl
      exact pow_le_pow_left₀ (abs_nonneg _) hl _
    refine (sum_le_sum (s:=univ) (fun i _ => hh i)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    change k * ((1/(k+1))*r)^2 ≤ r^2
    have : k ≤ (k+1)^2 := by nlinarith
    field_simp
    exact this
  · intro x hx
    apply closedBall_subset_ball (show r < 2*r by linarith)
    apply (dist_pi_le_iff hr.le).mpr
    intro i
    have he := (single_le_sum (f:=fun i => (x i-z i)^2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans hx
    rw [Real.dist_eq]
    exact (sq_le_sq₀ (abs_nonneg _) hr.le).mp (by simpa using he)

namespace DIFS
variable (D : DIFS A I) [LinearOrder I]

theorem euclidean_dimension (sep : D.Separate) (hm : Monotone D.chi) :
    ∀ᵐ z ∂D.selfAffine, Tendsto
      (fun r => Real.log (D.selfAffine.real (roundBall z r)) / Real.log r)
      (𝓝[>] 0) (𝓝 D.dim) := by
  filter_upwards [D.local_law sep hm D.coupling,Measure.support_mem_ae (μ:=D.selfAffine)] with z hz hs
  exact compare_balls hs hz (by positivity) (by norm_num) _ (round_compare z)

end DIFS

end DiagonalDimension

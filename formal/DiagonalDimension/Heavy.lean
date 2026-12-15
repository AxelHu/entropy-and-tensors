import DiagonalDimension.Coupling

/-! Small-scale lower local dimension via a finite weighted overlap argument. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] {R : ℕ} {ν : Measure (I → ℝ)}

variable {D} {U : Finset (W A n)} {r a b : ℝ}
variable (H : D.Sandwich R U r a b)

include H in
lemma Sandwich.near {x : W A n} (hx : x ∈ U) {z : I → ℝ}
    (hz : z ∈ tube R (D.L x) (D.B x)) :
    dist z (D.B x) ≤ R * Real.exp (-r) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  exact (hz i).trans (mul_le_mul_of_nonneg_left (H.small x hx i) (Nat.cast_nonneg R))

def patch (D : DIFS A I) (R : ℕ) (r : ℝ) (x : W A n) :=
  ball (D.B x) (((R:ℝ)+1)*Real.exp (-r))

variable [IsProbabilityMeasure ν]
include H

lemma Sandwich.weighted :
    ∑ x ∈ U, ν.real (D.patch R r x) * (D.law n).p x ≤ Real.exp (-a) := by
  refine average_events ν U _ _ (fun _ _ => measurableSet_ball) fun y => ?_
  rw [←sum_filter]
  refine le_trans (m_mono _ ?_) (H.mass y)
  intro x hx
  refine mem_filter.mpr ⟨(mem_filter.mp hx).1,fun i => ?_⟩
  have he := mem_ball.mp (mem_filter.mp hx).2
  rw [←Real.dist_eq]
  exact (dist_le_pi_dist (D.B x) y i).trans (by rw [dist_comm]; exact he.le)

lemma Sandwich.heavy (hc : D.Coupled R ν) (t : ℝ) :
    ν.real {z | Real.exp (-t) < ν.real (ball z (Real.exp (-r)))} ≤
      lost (D.law n) U + Real.exp (t-a) := by
  let P (x : W A n) := Real.exp (-t) < ν.real (D.patch R r x)
  refine (hc.split U _ P ?_).trans (add_le_add_right ?_ _)
  · intro x hx z hz he
    exact lt_of_lt_of_le hz (measureReal_mono (ball_subset_ball' (by
      linarith only [H.near hx he])))
  · rw [←mul_le_mul_iff_right₀ (Real.exp_pos (-t)),←Real.exp_add,show -t+(t-a)=-a by ring,
      Law.mass,mul_sum]
    refine le_trans ?_ (H.weighted (ν:=ν))
    refine le_trans (sum_le_sum (g:=fun x => ν.real (D.patch R r x) * (D.law n).p x) ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
    · exact fun x hx => mul_le_mul_of_nonneg_right (show P x from (mem_filter.mp hx).2).le
        ((D.law n).nn _)
    · exact fun x _ _ => mul_nonneg measureReal_nonneg ((D.law n).nn x)

end DIFS

end DiagonalDimension

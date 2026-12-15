import DiagonalDimension.Light
import DiagonalDimension.Squares

/-! The exceptional probabilities are summable on square depths. -/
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

variable [LinearOrder I] [IsProbabilityMeasure ν]

/-- Both estimates hold along the same square mesh, chosen only from the bracket. -/
lemma square_bounds (sep : D.Separate) (hm : Monotone D.chi) (hc : D.Coupled D.radius ν)
    {a b : ℝ} (ha : a < D.dim) (hb : D.dim < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᵐ z ∂ν, ∀ᶠ n : ℕ in atTop,
      ν.real (ball z (Real.exp (-(n^2*d)))) ≤ Real.exp (-(n^2*(a*d))) ∧
      Real.exp (-(n^2*(b*d))) ≤ ν.real (ball z (widen D.radius * Real.exp (-(n^2*d)))) := by
  obtain ⟨h,hp,M,C,d,α,β,_,hd,hlo,hhi,hh⟩ := D.blocks sep hm ha hb
  let E (n : ℕ) := {z | Real.exp (-(n*(a*d))) < ν.real (ball z (Real.exp (-(n*d))))}
  let F (n : ℕ) := {z | ν.real (ball z (widen D.radius * Real.exp (-(n*d)))) <
    Real.exp (-(n*(b*d)))}
  have he : ∀ᵐ z ∂ν, ∀ᶠ n : ℕ in atTop, z ∉ E (n^2) := by
    refine over_squares ν E C 1 (a*d-α) zero_le_one (sub_neg.mpr hlo) fun n hn => ?_
    obtain ⟨U,hu,hU⟩ := hh n hn
    rw [one_mul,mul_sub]
    exact (hU.heavy (hc.grouped hp) (n*(a*d))).trans (add_le_add_left hu _)
  have hf : ∀ᵐ z ∂ν, ∀ᶠ n : ℕ in atTop, z ∉ F (n^2) := by
    refine over_squares ν F C (rectFee I D.radius) (β-b*d)
      (by unfold rectFee; positivity) (sub_neg.mpr hhi) fun n hn => ?_
    obtain ⟨U,hu,hU⟩ := hh n hn
    rw [mul_sub (n:ℝ)]
    exact (hU.light (hc.grouped hp) (n*(b*d))).trans (add_le_add_left hu _)
  refine ⟨d,hd,?_⟩
  filter_upwards [he,hf] with z h₁ h₂
  filter_upwards [h₁,h₂] with n h₃ h₄
  simpa only [E,F,Set.mem_setOf,Nat.cast_pow,not_lt] using And.intro h₃ h₄

end DIFS

end DiagonalDimension

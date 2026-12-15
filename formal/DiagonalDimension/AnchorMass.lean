import DiagonalDimension.Tilted
import DiagonalDimension.Typical

/-! Uniform small-ball estimate after removing the atypical words. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable (S T : Mask I n)

variable [Fintype I] {R : ℕ}

def cluster (R : ℕ) (r : ℝ) (z : I → ℝ) (x : W A n) :=
  ∀ i, |D.B x i - z i| ≤ ((R:ℝ)+1)*Real.exp (-r)

lemma anchor_mass (hr : D.Radius R) (hs : Antitone S) (r b : ℝ)
    (ht : ∀ i, duration S i * D.chi i + b ≤ r) (z : I → ℝ) :
    (D.law n).mass ((D.typical S T b).filter (D.cluster R r z)) ≤
      Real.exp (n*boxFee I R - (D.lowPrice S - b)) := by
  let e := fun _ : I => Real.exp (-r)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mass,sum_mul]
  refine le_trans ?_ (D.tilt hr S hs e z)
  refine le_trans (sum_le_sum (s:=(D.typical S T b).filter (D.cluster R r z))
      (g:=fun x => (D.law n).p x * D.marked R S e z x) ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro x hx
    obtain ⟨hm,hc⟩ := mem_filter.mp hx
    have h : D.Contact R S e z x :=
      ⟨hc,fun _ i _ => Real.exp_le_exp.mpr (neg_le_neg ((short_length hm i).trans (ht i)))⟩
    simp only [marked,if_pos h]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (lower_info hm)) ((D.law n).nn x)
  · intro x _ _
    exact mul_nonneg ((D.law n).nn x) (by unfold marked; split <;> positivity)

end DIFS

end DiagonalDimension

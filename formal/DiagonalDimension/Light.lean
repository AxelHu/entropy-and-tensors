import DiagonalDimension.Heavy

/-! Upper local dimension: each occupied anchor tile costs at most one light ball. -/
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

def tile (D : DIFS A I) (R : ℕ) (U : Finset (W A n)) (r : ℝ) (c : I → ℤ) :=
  {z | ∃ w ∈ U, D.anchor r w = c ∧ z ∈ tube R (D.L w) (D.B w)}

def widen (R : ℕ) : ℝ := 2*R+2

include H
lemma Sandwich.diam {c : I → ℤ} {z y : I → ℝ}
    (hz : z ∈ D.tile R U r c) (hy : y ∈ D.tile R U r c) :
    dist z y < widen R * Real.exp (-r) := by
  obtain ⟨x,hx,h₁,h₂⟩ := hz
  obtain ⟨w,hw,h₃,h₄⟩ := hy
  have h : dist (D.B x) (D.B w) ≤ Real.exp (-r) :=
    (dist_pi_le_iff (Real.exp_pos _).le).mpr fun i => by
      rw [Real.dist_eq]
      exact D.anchor_near (h₁.trans h₃.symm) i
  have hh := H.near hw h₄
  rw [dist_comm] at hh
  unfold widen
  linarith only [H.near hx h₂,h,hh,Real.exp_pos (-r),
    dist_triangle z (D.B x) (D.B w), dist_triangle z (D.B w) y]

variable [IsProbabilityMeasure ν]

lemma Sandwich.light (hc : D.Coupled R ν) (t : ℝ) :
    ν.real {z | ν.real (ball z (widen R * Real.exp (-r))) < Real.exp (-t)} ≤
      lost (D.law n) U + rectFee I R * Real.exp (b-t) := by
  let E := {z | ν.real (ball z (widen R * Real.exp (-r))) < Real.exp (-t)}
  let V := U.image (D.anchor r)
  let T := fun c => E ∩ D.tile R U r c
  let F := ⋃ c ∈ V, T c
  have hf : ν.real (E \ F) ≤ lost (D.law n) U := by
    refine hc.outside _ _ fun x hx z hz he => hz.2 ?_
    exact Set.mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hx,hz.1,x,hx,rfl,he⟩
  have hv : ν.real F ≤ V.card * Real.exp (-t) := by
    refine tiny_union ν V T fun c _ => ?_
    rcases (T c).eq_empty_or_nonempty with h|⟨z,hz⟩
    · rw [h,measureReal_empty]
      positivity
    exact (measureReal_mono (fun y hy => mem_ball.mpr (H.diam hy.2 hz.2))).trans
      (show ν.real (ball z (widen R * Real.exp (-r))) < _ from hz.1).le
  have hs : E ⊆ E \ F ∪ F := fun _ hx => or_iff_not_imp_right.mpr fun h => ⟨hx,h⟩
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add hf ?_))
  rw [sub_eq_add_neg,Real.exp_add,←mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_right H.count (Real.exp_pos _).le)

end DIFS

end DiagonalDimension

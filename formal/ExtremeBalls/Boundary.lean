import ExtremeBalls.Radius
import ToleranceClocks.Colourful
import ToleranceTrees.Two

/-! A common closed radius gives the entire simplex boundary as the tolerance complex of congruent balls. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

open ToleranceTrees

variable {W E : Type} [Fintype W] [MetricSpace E] {p : W → E} {r : ℝ} {k : ℕ}

def balls (p : W → E) (r : ℝ) : Family W :=
  ToleranceClocks.nerveOf fun i => Metric.closedBall (p i) r

def Boundary (K : Family W) := ∀ S, S ∈ K ↔ S ≠ univ

lemma boundary_lb {K : Family W} (h : Boundary K) {d : ℕ} (hd : d+1 < Fintype.card W) :
    ¬ Collapses d K := by
  refine no_start (fun e => (h _).mp e rfl) ?_
  intro S hs
  exact (h _).mpr (by intro e; rw [e,card_univ] at hs; omega)

lemma tol_iff {u : ℝ} (hu : 0 ≤ u) (S : Finset W) :
    S ∈ tolerance k (balls p (Real.sqrt u)) ↔ u ∈ feasible p k S := by
  rw [mem_tolerance]
  constructor
  · rintro ⟨T,ht,_,hb⟩
    obtain ⟨x,hx⟩ := ToleranceClocks.mem_nerveOf.mp ht
    refine ⟨hu,S \ T,hb,x,?_⟩
    intro i hi he
    have hm : i ∈ T := by_contra (fun e => he (mem_sdiff.mpr ⟨hi,e⟩))
    rw [dist_comm]
    exact (Real.le_sqrt dist_nonneg hu).mp (Metric.mem_closedBall.mp (hx i hm))
  rintro ⟨_,D,hd,x,hx⟩
  refine ⟨S \ D,ToleranceClocks.mem_nerveOf.mpr ⟨x,?_⟩,sdiff_subset,?_⟩
  · intro i hi
    rw [Metric.mem_closedBall,dist_comm,Real.le_sqrt dist_nonneg hu]
    exact hx i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  apply le_trans (card_le_card ?_) hd
  intro i hi
  obtain ⟨hi,he⟩ := mem_sdiff.mp hi
  exact by_contra fun e => he (mem_sdiff.mpr ⟨hi,e⟩)

theorem Exact.boundary (h : Exact p r k) (hr : 0 < r) :
    ∃ b, 0 < b ∧ Boundary (tolerance k (balls p b)) := by
  obtain ⟨u,hu,h',he⟩ := h.bound hr
  refine ⟨_,Real.sqrt_pos_of_pos hu,?_⟩
  intro S
  rw [tol_iff hu.le]
  constructor
  · rintro hs rfl
    exact h'.not_ge (h.lower hs)
  intro hs
  obtain ⟨z,_,hz⟩ := not_subset.mp (show ¬(univ : Finset W) ⊆ S from
    fun e => hs (Subset.antisymm (subset_univ S) e))
  obtain ⟨hu,D,hd,x,hx⟩ := he z
  refine ⟨hu,D,hd,x,?_⟩
  intro i hi h
  exact hx i (mem_erase.mpr ⟨fun e => hz (e ▸ hi),mem_univ _⟩) h

#print axioms Exact.boundary

end ExtremeBalls

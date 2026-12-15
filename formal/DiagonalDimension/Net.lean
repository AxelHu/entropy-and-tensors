import DiagonalDimension.Dilate
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Uniformly heavy balls yield a finite net without a compactness assumption. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable (ν : Measure X) [IsProbabilityMeasure ν] (S : Set X)

lemma finite_net {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (h : ∀ x ∈ S, p ≤ ν.real (ball x r)) :
    ∃ U : Finset X, (U.card:ℝ)*p ≤ 1 ∧ S ⊆ ⋃ u : U, ball (u:X) (2*r) := by
  let good (U : Finset X) := (↑U : Set X) ⊆ S ∧
    (↑U : Set X).PairwiseDisjoint (fun x => ball x r)
  have cost (U : Finset X) (hU : good U) : (U.card:ℝ)*p ≤ 1 := by
    rw [←nsmul_eq_mul,←sum_const]
    refine (sum_le_sum (f:=fun _ => p) (g:=fun x => ν.real (ball x r))
      (fun x hx => h x (hU.1 hx))).trans ?_
    rw [←measureReal_biUnion_finset hU.2 (fun _ _ => measurableSet_ball)]
    exact measureReal_le_one
  let T := {n : ℕ | ∃ U, good U ∧ n = U.card}
  have hs : T.Nonempty := ⟨0,∅,by simp [good],rfl⟩
  have hb : BddAbove T := by
    refine ⟨⌊1/p⌋₊,?_⟩
    rintro _ ⟨U,hU,rfl⟩
    exact Nat.le_floor ((le_div_iff₀ hp).mpr (cost _ hU))
  obtain ⟨U,hU,he⟩ := Nat.sSup_mem hs hb
  refine ⟨U,cost U hU,fun x hx => ?_⟩
  by_contra hh
  have far (y : X) (hy : y ∈ U) : 2*r ≤ dist x y :=
    le_of_not_gt (fun hg => hh (Set.mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball.mpr hg⟩))
  have hn : x ∉ U := by
    intro hx'
    have ht := far x hx'
    rw [dist_self] at ht
    linarith
  have h' : good (insert x U) := by
    unfold good
    rw [coe_insert]
    refine ⟨Set.insert_subset hx hU.1,?_⟩
    rw [Set.pairwiseDisjoint_insert]
    refine ⟨hU.2,fun y hy _ => Set.disjoint_left.mpr fun z hz hz' => ?_⟩
    have he := mem_ball.mp hz
    rw [dist_comm] at he
    linarith only [dist_triangle x z y,he,mem_ball.mp hz',far y hy]
  have hf := le_csSup hb (show (insert x U).card ∈ T from ⟨_,h',rfl⟩)
  rw [he,card_insert_of_notMem hn] at hf
  omega

end DiagonalDimension

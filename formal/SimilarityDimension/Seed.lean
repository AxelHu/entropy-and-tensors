import SimilarityDimension.Walk
import SimilarityDimension.Price
import SimilarityDimension.Heart

/-! A fixed positive-word block produces a prescribed coarse net by equal-scalar comparisons. -/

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

open scoped commutatorElement
open Metric Filter Topology


def seeded (H : Subgroup (Spin E)) : Subgroup (Spin E) where
  carrier := {u | u ∈ H ∧ ∃ (b : ℕ) (c : ℝ), 0 ≤ c ∧ Price (D.moves b) c u}
  one_mem' := ⟨H.one_mem,0,0,le_rfl,price_one _⟩
  inv_mem' := by
    rintro u ⟨hu,b,c,hc,hp⟩
    exact ⟨H.inv_mem hu,b,c,hc,hp.inv⟩
  mul_mem' := by
    rintro u v ⟨hu,a,c,hc,hp⟩ ⟨hv,b,d,hd,hq⟩
    exact ⟨H.mul_mem hu hv,max a b,c+d,add_nonneg hc hd,
      (hp.more (D.moves_mono (le_max_left _ _))).mul (hq.more (D.moves_mono (le_max_right _ _)))⟩

omit [FiniteDimensional ℝ E] in
lemma ratio_mem {x y : List A} (hh : x.length = y.length) (hl : D.rat x = D.rat y) :
    (D.rot x)⁻¹*D.rot y ∈ D.moves x.length := by
  have hw : ∃ z : W A x.length, List.ofFn z = y := by
    rw [hh];exact ⟨y.get,List.ofFn_get _⟩
  obtain ⟨z,hz⟩ := hw
  exact ⟨x.get,z,by simp [L,hz,hl],by simp [O,hz]⟩

variable (U : Hub D.K)

omit [FiniteDimensional ℝ E] in
lemma ratio_price (x y : List A)
    (hx : (D.rot x)⁻¹ ∈ patch D.K U.r) (hy : (D.rot y)⁻¹ ∈ patch D.K U.r) :
    ⁅(D.rot x)⁻¹,(D.rot y)⁻¹⁆ ∈ D.seeded U.H := by
  have hu : ⁅(D.rot x)⁻¹,(D.rot y)⁻¹⁆ ∈ D.moves (y++x).length := by
    have hh := D.ratio_mem (x:=y++x) (y:=x++y)
      (by simp [add_comm]) (by simp [rat_append,mul_comm])
    simpa only [D.rot_append,mul_inv_rev,commutatorElement_def,inv_inv,mul_assoc] using hh
  exact ⟨derived_pair hx hy,_,1,zero_le_one,fun _ hp => hp.seed _ hu⟩

lemma seed_dense : U.H ≤ (D.seeded U.H).topologicalClosure := by
  let C := (D.seeded U.H).topologicalClosure
  have hc : IsClosed (C : Set (Spin E)) := Subgroup.isClosed_topologicalClosure _
  apply Subgroup.topologicalClosure_minimal _ _ hc
  refine Subgroup.commutator_le.mpr fun g hg u hu => ?_
  have h : IsClosed {v : Spin E | v*u*v⁻¹*u⁻¹ ∈ C} :=
    hc.preimage (by fun_prop : Continuous (fun v => v*u*v⁻¹*u⁻¹))
  rw [commutatorElement_def]
  refine closure_minimal ?_ h (D.inv_dense U.pos hg)
  rintro _ ⟨hx,x,rfl⟩
  let l := (D.rot x)⁻¹
  have h' : IsClosed {v : Spin E | l*v*l⁻¹*v⁻¹ ∈ C} :=
    hc.preimage (by fun_prop : Continuous (fun v => l*v*l⁻¹*v⁻¹))
  refine closure_minimal ?_ h' (D.inv_dense U.pos hu)
  rintro _ ⟨hy,y,rfl⟩
  exact Subgroup.le_topologicalClosure _ (D.ratio_price U x y hx hy)

end SIFS

end SimilarityDimension

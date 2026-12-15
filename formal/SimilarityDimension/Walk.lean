import SimilarityDimension.CompactRotations
import SimilarityDimension.Patches
import SimilarityDimension.Clock
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! The closed rotation group and dense positive words inside each open patch. -/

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


def K : Subgroup (Spin E) := (Subgroup.closure (Set.range D.rot)).topologicalClosure

omit [FiniteDimensional ℝ E] in
lemma K_closed : IsClosed (D.K : Set (Spin E)) := Subgroup.isClosed_topologicalClosure _

omit [FiniteDimensional ℝ E] in
lemma rot_mem (x : List A) : D.rot x ∈ D.K :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨x,rfl⟩)

omit [FiniteDimensional ℝ E] in
lemma U_mem (a : A) : D.U a ∈ D.K := by simpa [rot] using D.rot_mem [a]

omit [FiniteDimensional ℝ E] in
lemma O_mem (x : W A n) : D.O x ∈ D.K := D.rot_mem _

lemma rot_dense {g : Spin E} (hg : g ∈ D.K) : g ∈ closure (Set.range D.rot) := by
  change g ∈ closure (Subgroup.closure (Set.range D.rot) : Set (Spin E)) at hg
  rw [←closure_submonoidClosure_eq_closure_subgroupClosure] at hg
  refine closure_mono ?_ hg
  intro x hx
  change x ∈ Submonoid.closure (Set.range D.rot) at hx
  induction hx using Submonoid.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u++v,D.rot_append u v⟩

lemma inv_dense {r : ℝ} (hr : 0 < r) {g : Spin E} (hg : g ∈ patch D.K r) :
    g ∈ closure {u : Spin E | u ∈ patch D.K r ∧ ∃ x : List A, u = (D.rot x)⁻¹} := by
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨_,⟨x,rfl⟩,hh⟩ :=
    Metric.mem_closure_iff.mp (D.rot_dense (D.K.inv_mem (patch_le _ _ hg))) (min r ε)
      (by positivity)
  rw [←spin_dist_inv,inv_inv,dist_comm,lt_min_iff] at hh
  exact ⟨_,⟨patch_open hg (D.K.inv_mem (D.rot_mem x)) hh.1.le,x,rfl⟩,by rw [dist_comm];exact hh.2⟩

def moves (b : ℕ) : Set (Spin E) :=
  {u | ∃ x y : W A b, D.L x = D.L y ∧ u = (D.O x)⁻¹*D.O y}

omit [FiniteDimensional ℝ E] in
lemma moves_mono : Monotone D.moves := by
  intro a b h u hu
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm]
  let w : W A d := fun _ => Classical.choice D.letters
  obtain ⟨x,y,he,rfl⟩ := hu
  exact ⟨cat (w,x),cat (w,y),by simp [L_cat,he],by simp [O_cat,mul_assoc]⟩

end SIFS

end SimilarityDimension

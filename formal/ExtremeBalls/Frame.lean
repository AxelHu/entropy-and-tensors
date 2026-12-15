import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Coordinate faces of the Euclidean simplex. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

abbrev Space (V : Type) := EuclideanSpace ℝ V

variable {V : Type} [DecidableEq V] [Fintype V]

def axis (i : V) : Space V := EuclideanSpace.single i 1

def ray (I : Finset V) : Space V := ∑ i ∈ I, axis i

variable {I J : Finset V} {i j : V}

@[simp] lemma axis_pair (i j : V) : ⟪axis i, axis j⟫ = if i = j then 1 else 0 := by
  unfold axis
  have h := EuclideanSpace.inner_single_left i (1:ℝ) (EuclideanSpace.single j 1)
  simpa [EuclideanSpace.single,PiLp.single_apply] using h

lemma ray_left (I : Finset V) (u : Space V) : ⟪ray I, u⟫ = ∑ i ∈ I, ⟪axis i, u⟫ :=
  sum_inner _ _ _

lemma ray_right (I : Finset V) (u : Space V) : ⟪u, ray I⟫ = ∑ i ∈ I, ⟪u, axis i⟫ :=
  inner_sum _ _ _

@[simp] lemma ray_axis (I : Finset V) (i : V) :
    ⟪ray I, axis i⟫ = if i ∈ I then 1 else 0 := by
  simp only [ray_left,axis_pair]
  exact sum_ite_eq' I i (fun _ => (1:ℝ))

@[simp] lemma axis_ray (i : V) (I : Finset V) :
    ⟪axis i, ray I⟫ = if i ∈ I then 1 else 0 := by rw [real_inner_comm,ray_axis]

@[simp] lemma ray_pair (I : Finset V) : ⟪ray I, ray I⟫ = #I := by
  rw [ray_left]
  simp

@[simp] lemma ray_compl (I : Finset V) : ⟪ray Iᶜ, ray I⟫ = 0 := by
  rw [ray_left]
  exact sum_eq_zero fun i hi => by simp [mem_compl.mp hi]

omit [DecidableEq V] in
lemma sq_dist (x y : Space V) : dist x y ^ 2 = ⟪x,x⟫ - 2*⟪x,y⟫ + ⟪y,y⟫ := by
  rw [dist_eq_norm,norm_sub_sq_real,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

end ExtremeBalls

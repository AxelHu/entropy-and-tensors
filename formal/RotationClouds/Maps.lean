import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sum

/-! Three similarities, in the Euclidean metric on real three-space. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Letter := Option Bool

def north : Space := !₂[0,1,0]

def rot : Bool → Space → Space
  | false, x => !₂[(3*x 0 - 4*x 1)/5,(4*x 0 + 3*x 1)/5,x 2]
  | true, x => !₂[x 0,(3*x 1 - 4*x 2)/5,(4*x 1 + 3*x 2)/5]

def F (t : ℝ) : Letter → Space → Space
  | none, x => t • x + (1 - t) • north
  | some i, x => t • rot i x

lemma dist_sq (x y : Space) : dist x y ^ 2 =
    (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rfl

lemma rot_dist (i : Bool) (x y : Space) : dist (rot i x) (rot i y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,dist_sq,dist_sq]
  cases i <;> simp [rot] <;> ring

lemma rot_onto (i : Bool) : Function.Surjective (rot i) := by
  intro y
  cases i
  · refine ⟨!₂[(3*y 0 + 4*y 1)/5,(-4*y 0 + 3*y 1)/5,y 2],?_⟩
    ext j
    fin_cases j <;> simp [rot] <;> ring
  · refine ⟨!₂[y 0,(3*y 1 + 4*y 2)/5,(-4*y 1 + 3*y 2)/5],?_⟩
    ext j
    fin_cases j <;> simp [rot] <;> ring

@[simp] lemma rot_zero (i : Bool) : rot i 0 = 0 := by
  ext j
  cases i <;> fin_cases j <;> simp [rot]

@[simp] lemma north_dist : dist north 0 = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1),dist_sq]
  norm_num [north];rfl

lemma sim {t : ℝ} (ht : 0 < t) (a : Letter) (x y : Space) :
    dist (F t a x) (F t a y) = t * dist x y := by
  cases a <;> simp [F,dist_smul₀,abs_of_pos ht,rot_dist]

lemma sim_bijective {t : ℝ} (ht : 0 < t) (a : Letter) : Function.Bijective (F t a) := by
  constructor
  · intro x y h
    have e := sim ht a x y
    rw [h, dist_self] at e
    exact dist_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left ht.ne')
  · intro y
    cases a with
    | none =>
      refine ⟨t⁻¹ • (y - (1-t) • north),?_⟩
      rw [F,smul_inv_smul₀ ht.ne',sub_add_cancel]
    | some i =>
      obtain ⟨x,hx⟩ := rot_onto i (t⁻¹ • y)
      exact ⟨x,by rw [F,hx,smul_inv_smul₀ ht.ne']⟩

@[simp] lemma zero_fixed (t : ℝ) (i : Bool) : F t (some i) 0 = 0 := by simp [F]

@[simp] lemma north_fixed (t : ℝ) : F t none north = north := by
  rw [F,← add_smul, add_sub_cancel,one_smul]

end RotationClouds

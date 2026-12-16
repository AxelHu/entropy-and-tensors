import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sum

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 2)
abbrev Letter := Option Bool

def north : Space := !₂[0,1]

def digit : Letter → Space
  | none => north
  | some false => 0
  | some true => !₂[1,0]

def F (t : ℝ) (i : Letter) (x : Space) := t • x + (1-t) • digit i

lemma dist_sq (x y : Space) : dist x y ^ 2 =
    (x 0-y 0)^2 + (x 1-y 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

@[simp] lemma north_dist : dist north 0 = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1),dist_sq]
  norm_num [north]

lemma digit_le (i : Letter) : dist (digit i) 0 ≤ 1 := by
  rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1),dist_sq]
  rcases i with _ | (_|_) <;> norm_num [digit,north]

lemma sim {t : ℝ} (ht : 0 < t) (a : Letter) (x y : Space) :
    dist (F t a x) (F t a y) = t * dist x y := by
  simp [F,dist_smul₀,abs_of_pos ht]

lemma sim_bijective {t : ℝ} (ht : 0 < t) (a : Letter) : Function.Bijective (F t a) := by
  constructor
  · intro x y h
    have e := sim ht a x y
    rw [h, dist_self] at e
    exact dist_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left ht.ne')
  · intro y
    refine ⟨t⁻¹ • (y - (1-t) • digit a),?_⟩
    rw [F,smul_inv_smul₀ ht.ne',sub_add_cancel]

@[simp] lemma zero_fixed (t : ℝ) : F t (some false) 0 = 0 := by simp [F,digit]

@[simp] lemma north_fixed (t : ℝ) : F t none north = north := by
  rw [F,digit,← add_smul, add_sub_cancel,one_smul]

end TriangleClouds

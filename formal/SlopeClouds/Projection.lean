import SlopeClouds.Arcs

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def axis (v : ℝ) : Plane := !₂[1/denom v, v/denom v]

lemma axis_unit (v : ℝ) : ‖axis v‖ = 1 := by
  have h : (denom v)^2 = 1+v^2 := Real.sq_sqrt (by positivity)
  have hh : ‖axis v‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1/denom v)^2 + (v/denom v)^2 = 1
    rw [div_pow,div_pow,one_pow,←add_div, h,div_self (by positivity)]
  nlinarith [norm_nonneg (axis v)]

lemma direction_axis (v : ℝ) (x : Plane) : direction v x = inner ℝ x (axis v) := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change (x 0 + v * x 1)/denom v = (1/denom v) * x 0 + (v/denom v) * x 1
  ring

end SlopeClouds

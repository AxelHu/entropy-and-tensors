import RealOverlap.FluxIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! An integrated threshold-loss inequality for two arbitrary finitely supported real laws. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open MeasureTheory
variable {A B : Type*} [Fintype A] [Fintype B]
  (μ : Law A) (ν : Law B) (X : A → ℝ) (Y : B → ℝ)

def charge (z : A × B) (a : ℝ) :=
  flux μ ν X (fun y => -Y y) true z (a-X z.1)
   + flux μ ν (fun x => -X x) Y false z (X z.1-a)

lemma charge_bound (a : ℝ) :
    testCost μ ν X Y a ≤ ∑ z, charge μ ν X Y z a := by
  simpa only [charge, flux, mul_add] using cut_bound μ ν X Y a

lemma charge_i (z : A × B) : Integrable (charge μ ν X Y z) :=
  ((flux_i μ ν X (fun y => -Y y) true z).comp_sub_right (X z.1)).add
    ((flux_i μ ν (fun x => -X x) Y false z).comp_sub_left (X z.1))

lemma cost_nn (a : ℝ) : 0 ≤ testCost μ ν X Y a := by
  rw [testCost, H_diff]
  let μ' := productLaw μ ν
  let k := sumKey X Y
  let d := cut X (B:=B) a
  refine sum_nonneg fun z _ => ?_
  rcases (μ'.nn z).eq_or_lt with hz|hz
  · rw [show (productLaw μ ν).p z = 0 from hz.symm, zero_mul]
  have hsub : cell (finer k d) z ⊆ cell k z :=
    fun w hw => mem_cell.mpr (congrArg Prod.fst (mem_cell.mp hw))
  exact mul_nonneg hz.le (Real.log_nonneg ((one_le_div
    (hz.trans_le (μ'.self_le (finer k d) z))).mpr (sum_le_sum_of_subset_of_nonneg
      hsub fun w _ _ => μ'.nn w)))

private lemma charge_eq (z : A × B) :
    (∫ a, charge μ ν X Y z a) =
      (∫ u, flux μ ν X (fun y => -Y y) true z u) +
      (∫ u, flux μ ν (fun x => -X x) Y false z u) := by
  unfold charge
  rw [integral_add
    ((flux_i μ ν X (fun y => -Y y) true z).comp_sub_right (X z.1))
    ((flux_i μ ν (fun x => -X x) Y false z).comp_sub_left (X z.1)),
    integral_sub_right_eq_self, integral_sub_left_eq_self]

/-- Natural logarithms. On a product law, the integral over all real
cuts of the entropy of the threshold of X conditional on X+Y is at
most 36 times the geometric mean of the mean pair distances. -/
theorem integrated_threshold :
    (∫ a, testCost μ ν X Y a) ≤ 36 * √(dispersion μ X * dispersion ν Y) := by
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall
    (fun a => cost_nn μ ν X Y a)) (integrable_finset_sum univ
      (fun z _ => charge_i μ ν X Y z)) (Filter.Eventually.of_forall
        (fun a => charge_bound μ ν X Y a))) ?_
  rw [integral_finset_sum _ (fun z _ => charge_i μ ν X Y z)]
  simp_rw [charge_eq]
  rw [sum_add_distrib, ← integral_finset_sum _
       (fun z _ => flux_i μ ν X (fun y => -Y y) true z),
      ← integral_finset_sum _ (fun z _ => flux_i μ ν (fun x => -X x) Y false z)]
  have hl := totalFlux_bound μ ν X (fun y => -Y y) true
  have hr := totalFlux_bound μ ν (fun x => -X x) Y false
  rw [dispersion_neg] at hl hr
  refine (add_le_add hl hr).trans ?_
  exact le_of_eq (by ring)

end RealOverlap

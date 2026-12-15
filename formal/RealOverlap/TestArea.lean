import RealOverlap.TestIntegral

/-! Integrability and the exact non-vacuous threshold bound, in nats. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open MeasureTheory
variable {A B : Type*} [Fintype A] [Fintype B]
  (μ : Law A) (ν : Law B) (X : A → ℝ) (Y : B → ℝ)

omit [Fintype A] [Fintype B] in
private lemma cut_eq_measurable (x y : A × B) :
    MeasurableSet {a | cut X a x = cut X a y} := by
  let E (z : A × B) := Set.Ici (X z.1)
  have hm : ∀ z, MeasurableSet (E z) := fun _ => measurableSet_Ici
  have he : {a | cut X a x = cut X a y} = E x ∩ E y ∪ (E x)ᶜ ∩ (E y)ᶜ := by
    ext a
    by_cases hx : X x.1 ≤ a <;> by_cases hy : X y.1 ≤ a <;> simp [cut,E,hx,hy]
    exact ⟨not_le.mp hx,not_le.mp hy⟩
  rw [he]
  exact ((hm x).inter (hm y)).union ((hm x).compl.inter (hm y).compl)

lemma cost_measurable : Measurable (testCost μ ν X Y) := by
  unfold testCost
  apply Measurable.sub _ measurable_const
  simp only [H, mass, cell, sum_filter]
  apply Measurable.neg
  refine Finset.measurable_sum _ fun z _ => Measurable.mul measurable_const
    (Measurable.log (Finset.measurable_sum _ fun w _ => ?_))
  apply Measurable.ite _ measurable_const measurable_const
  by_cases h : sumKey X Y w = sumKey X Y z
  · simp only [finer, Prod.mk.injEq, h, true_and]
    exact cut_eq_measurable X w z
  · simp [finer, h]

theorem cost_integrable : Integrable (testCost μ ν X Y) := by
  apply (integrable_finset_sum univ (fun z _ => charge_i μ ν X Y z)).mono'
    (cost_measurable μ ν X Y).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun a => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (cost_nn ..)]
  exact charge_bound ..

theorem threshold_area :
    Integrable (testCost μ ν X Y) ∧
    (∫ a, testCost μ ν X Y a) ≤ 36 * √(dispersion μ X * dispersion ν Y) :=
  ⟨cost_integrable .., integrated_threshold ..⟩

end RealOverlap

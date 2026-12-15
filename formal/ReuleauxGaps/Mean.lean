import ReuleauxGaps.Energy
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! A nonzero mean would force a nonintegrable pole. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter Topology

lemma pole {u v : ℝ → ℝ} {m : ℝ} (hu : Integrable u area)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 m))
    (he : ∀ x ∈ half, |v x| ≤ 5*x*|u x|) : m = 0 := by
  by_contra hn
  have hm := abs_pos.mpr hn
  have h1 : ∀ᶠ x in 𝓝[>] 0, |m|/2 < |v x| :=
    hv.abs.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ half := Ioo_mem_nhdsGT (by linarith [L_bounds.1])
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.and h2)
  change 0 < a at ha
  have sub : Ioo (0:ℝ) a ⊆ half := fun _ hx => (h hx).2
  have h3 := (hu.mono_measure (Measure.restrict_mono_set volume sub)).abs.const_mul (10/|m|)
  have h4 : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 a) := by
    apply h3.mono' (measurable_id.inv.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx' := hx.1
    have heq := (h hx).1.le.trans (he x (h hx).2)
    rw [id_eq,Real.norm_of_nonneg (inv_nonneg.mpr hx'.le)]
    field_simp
    nlinarith
  have bad := intervalIntegral.integrableOn_Ioo_rpow_iff (s:= -1) ha
  simp only [Real.rpow_neg_one,lt_self_iff_false,iff_false] at bad
  exact bad h4

lemma mean_zero {u : ℝ → ℝ} {A : ℝ → ℝ → ℝ}
    (hm : Measurable u) (hu : Integrable u area)
    (hA : Measurable (Function.uncurry A))
    (hb : ∀ s ∈ half, ∀ t ∈ half, |A s t| ≤ 3)
    (ht : ∀ t ∈ half, Tendsto (fun s => A s t) (𝓝[>] 0) (𝓝 1))
    (he : ∀ x ∈ half, |∫ y, A x y*u y ∂area| ≤ 5*x*|u x|) :
    (∫ s, u s ∂area) = 0 := by
  apply pole (v:=fun x => ∫ y, A x y*u y ∂area) hu _ he
  apply tendsto_integral_filter_of_dominated_convergence (fun t => 3*|u t|)
  · exact Eventually.of_forall (fun x =>
      ((hA.comp (measurable_const (a:=x) |>.prodMk measurable_id)).mul hm).aestronglyMeasurable)
  · have h2 : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ half := Ioo_mem_nhdsGT (by linarith [L_bounds.1])
    filter_upwards [h2] with s hs
    filter_upwards [ae_half] with t h
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb s hs t h) (abs_nonneg _)
  · exact hu.abs.const_mul _
  · filter_upwards [ae_half] with t h
    simpa using (ht t h).mul_const (u t)

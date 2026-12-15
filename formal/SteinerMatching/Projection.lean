import SteinerMatching.Weights
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Metric
open scoped RealInnerProductSpace

/-! A radial integral of absolute linear functionals. -/
noncomputable section
namespace SteinerMatching
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 1000000

def test (x v : E) := max (2-‖v‖) 0 * |⟪v,x⟫|

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma test_continuous (x : E) : Continuous (test x) :=
  ((continuous_const.sub continuous_norm).max continuous_const).mul
    ((continuous_id.inner continuous_const).abs)

lemma test_integrable (x : E) : Integrable (test x) := by
  apply (test_continuous x).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0:E) 2) ?_
  intro y hy
  rw [mem_closedBall,dist_zero_right,not_le] at hy
  unfold test
  rw [max_eq_right (by linarith : 2-‖y‖ ≤ 0),zero_mul]

lemma test_invariant {x y : E} (h : ‖x‖ = ‖y‖) :
    (∫ v, test x v) = ∫ v, test y v := by
  let f : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (x-y))ᗮ.reflection
  have hf : f x = y := Submodule.reflection_sub h
  have hp : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
  rw [← f.measurePreserving.integral_comp hp (test y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [test,← hf,f.norm_map,f.inner_map_map]

lemma radial_law [Nontrivial E] :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, (∫ v, test x v) = c*‖x‖ := by
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u=‖v‖⁻¹ • v from rfl, norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨∫ v, test u v, ?_, fun x => ?_⟩
  · apply integral_pos_of_integrable_nonneg_nonzero (x:=u)
      (test_continuous u) (test_integrable u)
    · exact fun v => mul_nonneg (le_max_right _ _) (abs_nonneg _)
    · norm_num [test,hu,real_inner_self_eq_norm_sq]
  · have hn : ‖x‖=‖‖x‖ • u‖ := by rw [norm_smul_of_nonneg (norm_nonneg x),hu,mul_one]
    rw [test_invariant hn,mul_comm (∫ v, test u v),← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [test,real_inner_smul_right,abs_mul,abs_norm]
    ring

end SteinerMatching

import StarRatio.Features
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The mean on a sphere of a function of one coordinate. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000

lemma Cone.cont {f} (h : Cone f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | mon n => exact continuous_id.pow _
  | add _ _ a b => exact a.add b
  | scale _ _ h => exact continuous_const.mul h

lemma abs_arg {q t : ℝ} (h : 0 ≤ q) (hb : q ≤ 1) (ht : |t| ≤ 1) :
    |q*t| ≤ 1 := by
  rw [abs_mul,abs_of_nonneg h]
  exact mul_le_one₀ hb (abs_nonneg _) ht

variable (E)
def mean (f : ℝ → ℝ) (q : ℝ) :=
  ∫ x, f (q*⟪(pole E:E),(x:E)⟫) ∂uniform E

lemma mean_mon (n : ℕ) (q : ℝ) : mean E (fun t => t^n) q = q^n*mom E n := by
  simp only [mean,mom,mul_pow,integral_const_mul]

lemma mean_zero (q : ℝ) : mean E (fun _ => 0) q=0 := by simp [mean]

lemma mean_scale (c : ℝ) (f : ℝ → ℝ) (q : ℝ) :
    mean E (fun t => c*f t) q=c*mean E f q := integral_const_mul _ _

lemma mean_add {f g} (hf : Cone f) (hg : Cone g) (q : ℝ) :
    mean E (fun t => f t+g t) q=mean E f q+mean E g q :=
  integral_add (avg_int (hf.cont.comp (by fun_prop))) (avg_int (hg.cont.comp (by fun_prop)))

lemma mean_limit {q : ℝ} (hq : 0 ≤ q) (hb : q ≤ 1) :
    Tendsto (fun n => mean E (trunc n) q) atTop (𝓝 (mean E saving q)) := by
  unfold mean
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact ((trunc_cone n).cont.comp (show Continuous
      (fun x : Shell E => q*⟪(pole E:E),(x:E)⟫) by fun_prop)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (trunc_abs n (abs_arg hq hb (inner_shell (pole E) x))).trans (trunc_one n).2
  · exact Eventually.of_forall fun x => trunc_limit (abs_arg hq hb (inner_shell (pole E) x))

lemma remaining (q : ℝ) :
    1-mean E saving q = ∫ x, Real.sqrt (1-q*⟪(pole E:E),(x:E)⟫) ∂uniform E := by
  unfold mean saving
  rw [integral_sub (integrable_const _) (avg_int (by fun_prop))]
  simp

def chord := amp 1 * (1-mean E saving 1)

lemma chord_average (u : Shell E) :
    (∫ x, ‖(u:E)-(x:E)‖ ∂uniform E) = chord E := by
  rw [chord,remaining,←integral_const_mul,
    ← zonal u (pole E) (fun t => amp 1 * Real.sqrt (1-1*t))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [amp]
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤1+1)]
  have he : ‖(u:E)-(x:E)‖^2=(1+1:ℝ)*(1-1*⟪(u:E),(x:E)⟫) := by
    rw [norm_sub_sq_real,norm_shell,norm_shell];ring
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

end StarRatio

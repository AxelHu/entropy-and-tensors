import StarRatio.Mean
import StarRatio.Line

/-! The three-dimensional radial comparison transfers to every higher dimension. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000

lemma line_limit {q : ℝ} (hq : 0 ≤ q) (hb : q ≤ 1) :
    Tendsto (fun n => line (trunc n) q) atTop (𝓝 (line saving q)) := by
  have h {x : ℝ} (hx : x ∈ Set.uIoc (-1:ℝ) 1) : |q*x| ≤ 1 := by
    rw [Set.uIoc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
    exact abs_arg hq hb (abs_le.mpr ⟨hx.1.le,hx.2⟩)
  unfold line
  apply Tendsto.div_const
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun n =>
      ((trunc_cone n).cont.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]
      exact (trunc_abs n (h hx)).trans (trunc_one n).2
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun x hx => trunc_limit (h hx)

variable (E)
lemma mom_vs_line (hd : 3 ≤ finrank ℝ E) (n : ℕ) :
    mom E n ≤ line (fun t => t^n) 1 ∧
    (finrank ℝ E=3 → mom E n = line (fun t => t^n) 1) := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [hk,← two_mul]
    have hp : 0 < (2:ℝ)*k+1 := by positivity
    constructor
    · exact (mul_le_mul_iff_right₀ hp).mp ((mom_ub E hd k).trans_eq (line_even k).symm)
    · intro h
      exact mul_left_cancel₀ hp.ne' ((mom_three E h k).trans (line_even k).symm)
  · rw [hk,mom_odd,line_odd];simp

lemma cone_line {f} (hf : Cone f) (hd : 3 ≤ finrank ℝ E)
    {q : ℝ} (hq : 0 ≤ q) (hb : q ≤ 1) :
    amp 1*mean E f 1-amp q*mean E f q ≤ amp 1*line f 1-amp q*line f q ∧
    (finrank ℝ E=3 → mean E f 1=line f 1) := by
  induction hf with
  | zero => simp [mean_zero,line_zero]
  | mon n =>
    rw [mean_mon,mean_mon,line_mon _ q,one_pow,one_mul]
    have h : amp q*q^(n+1) ≤ amp 1 := by
      calc
        _ ≤ amp q*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq hb) (Real.sqrt_nonneg _)
        _ = amp q := mul_one _
        _ ≤ amp 1 := Real.sqrt_le_sqrt (by linarith)
    obtain ⟨h₁,h₂⟩ := mom_vs_line E hd (n+1)
    rw [←mul_assoc,←sub_mul,←mul_assoc (amp q) _ (line _ _),←sub_mul]
    exact ⟨mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h),h₂⟩
  | add hf hg ih jh =>
    rw [mean_add E hf hg,mean_add E hf hg,line_add hf.cont hg.cont,line_add hf.cont hg.cont]
    exact ⟨by linarith [ih.1,jh.1],fun h => by rw [ih.2 h,jh.2 h]⟩
  | @scale f c hc hf ih =>
    rw [mean_scale,mean_scale,line_scale,line_scale]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left ih.1 hc],fun h => by rw [ih.2 h]⟩

lemma radial_comparison (hd : 3 ≤ finrank ℝ E) {q : ℝ} (hq : 0 < q) (hb : q ≤ 1) :
    amp q*(1-mean E saving q) ≤ chord E := by
  have h := le_of_tendsto_of_tendsto
    (((mean_limit E zero_le_one le_rfl).const_mul (amp 1)).sub
      ((mean_limit E hq.le hb).const_mul (amp q)))
    (((line_limit zero_le_one le_rfl).const_mul (amp 1)).sub
      ((line_limit hq.le hb).const_mul (amp q)))
    (Eventually.of_forall fun n => (cone_line E (trunc_cone n) hd hq.le hb).1)
  unfold chord
  linarith [line_bound hq hb,line_chord]

lemma chord_three (hd : finrank ℝ E=3) : chord E=4/3 := by
  have h := tendsto_nhds_unique_of_eventuallyEq
    (mean_limit E zero_le_one le_rfl) (line_limit zero_le_one le_rfl)
    (Eventually.of_forall fun n => (cone_line E (trunc_cone n) hd.ge zero_le_one le_rfl).2 hd)
  rw [chord,h,line_chord]

lemma chord_min (hd : 3 ≤ finrank ℝ E) : 4/3 ≤ chord E := by
  have h := le_of_tendsto_of_tendsto
    (((mean_limit E zero_le_one le_rfl).const_mul (amp 1)).sub
      ((mean_limit E le_rfl zero_le_one).const_mul (amp 0)))
    (((line_limit zero_le_one le_rfl).const_mul (amp 1)).sub
      ((line_limit le_rfl zero_le_one).const_mul (amp 0)))
    (Eventually.of_forall fun n => (cone_line E (trunc_cone n) hd le_rfl zero_le_one).1)
  have ha : mean E saving 0=0 := by simp [mean,saving]
  have hb : line saving 0=0 := by simp [line,saving]
  unfold chord
  rw [ha,hb] at h
  linarith [line_chord]

lemma chord_one (hd : 3 ≤ finrank ℝ E) : 1 ≤ chord E := by linarith [chord_min E hd]

end StarRatio

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Single crossing for the positive part of the sine Green kernel. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace SlitRendezvous
set_option maxHeartbeats 1200000
variable {a b c t u s d p q : ℝ} {g f : ℝ → ℝ}


def wave (x : ℝ) := sin (x/2)
def crest (x : ℝ) := wave (max x 0)

@[fun_prop] lemma wave_cont : Continuous wave := by unfold wave; fun_prop
@[fun_prop] lemma crest_cont : Continuous crest := by unfold crest; fun_prop
@[simp] lemma wave_zero : wave 0 = 0 := by simp [wave]
lemma crest_up (h : 0 ≤ a) : crest a = wave a := by simp [crest,max_eq_left h]
lemma crest_flat (h : a ≤ 0) : crest a = 0 := by simp [crest,max_eq_right h]
lemma wave_pos (ha : 0 < a) (hu : a < π) : 0 < wave a :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
lemma wave_nn (ha : 0 ≤ a) (hu : a < π) : 0 ≤ wave a := by
  rcases ha.eq_or_lt with h | h
  · rw [← h,wave_zero]
  exact (wave_pos h hu).le

lemma wave_det (s u t : ℝ) :
    wave (t-s) * wave u - wave (u-s) * wave t = wave s * wave (t-u) := by
  unfold wave
  rw [sub_div,sub_div,sub_div,sin_sub,sin_sub,sin_sub]; ring

lemma crest_cross (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ u) (hu : u < π) :
    crest (t-s) * wave u ≤ crest (u-s) * wave t := by
  by_cases h : s ≤ t
  · rw [crest_up (by linarith : 0 ≤ t-s),crest_up (by linarith : 0 ≤ u-s)]
    linarith [wave_det s t u, mul_nonneg (wave_nn hs.le (by linarith))
      (wave_nn (by linarith : 0 ≤ u-t) (by linarith))]
  rw [crest_flat (by linarith : t-s ≤ 0),zero_mul]
  exact mul_nonneg (wave_nn (by exact le_max_right _ _) (by
    exact max_lt (by linarith) (by linarith))) (wave_nn ht (by linarith))

lemma crest_rise (hs : 0 < s) (ht : 0 < t) (ht' : t < u)
    (hu : u < π) (hs' : s < u) :
    crest (t-s) * wave u < crest (u-s) * wave t := by
  rw [crest_up (by linarith : 0 ≤ u-s)]
  by_cases h : s ≤ t
  · rw [crest_up (by linarith : 0 ≤ t-s)]
    linarith [wave_det s t u, mul_pos (wave_pos hs (by linarith))
      (wave_pos (by linarith : 0 < u-t) (by linarith))]
  rw [crest_flat (by linarith : t-s ≤ 0),zero_mul]
  exact mul_pos (wave_pos (by linarith) (by linarith)) (wave_pos ht (by linarith))

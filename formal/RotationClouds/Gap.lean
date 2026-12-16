import RotationClouds.Pack
import RotationClouds.Definition
import RotationClouds.Box

/-! Convert geometric-scale packings to a strict gap between dimension exponents. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def gap (t : ℝ) := Real.log 5 / -Real.log t
def cloudRate := Real.log 2 / Real.log 5

lemma log₅ : 0 < Real.log 5 := Real.log_pos (by norm_num)
lemma log₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
lemma log₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)

variable {K : Set Space} {t : ℝ}

lemma small_bounds (h : 0 < t) (h' : t < 1) (n : ℕ) :
    small t n ≤ t^n ∧ small t n ≤ (t^n)^(1+gap t) := by
  have he : gap t * (-Real.log t) = Real.log 5 :=
    div_mul_cancel₀ _ (neg_pos.mpr (Real.log_neg h h')).ne'
  have hp := pow_pos h n
  constructor
  · apply div_le_self hp.le
    have ht : 1 ≤ (5:ℝ)^n := one_le_pow₀ (by norm_num)
    linarith
  · rw [← Real.log_le_log_iff (by unfold small;positivity) (by positivity),
      Real.log_rpow hp,small,Real.log_div hp.ne' (by positivity),Real.log_mul
      (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    linarith [congrArg (fun x : ℝ => (n:ℝ)*x) he,log₃]

lemma rate_lower (ht : 0 < t) (h' : t < 1)
    (hf : Fixed (F t) K) (hz : 0 ∈ K) (hv : north ∈ K) :
    cloudRate ≤ localRate K (gap t) := by
  apply le_local
  rintro s ⟨_,C,ρ,hC,hρ,_,hc⟩
  rw [cloudRate,div_le_iff₀ log₅]
  by_contra! ha
  have hg : 0 < Real.log 2 - s * Real.log 5 := sub_pos.mpr ha
  obtain ⟨n,hn,hx⟩ := (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_gt_atTop ((Real.log C + s*Real.log 3) /
        (Real.log 2 - s*Real.log 5)))).and
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le h').eventually
        (gt_mem_nhds hρ))).exists
  obtain ⟨h₀,h₁⟩ := small_bounds ht h' n
  have hu := (count ht hf hv n).trans (hc 0 hz _ _ (by unfold small; positivity) h₀ h₁ hx)
  rw [show t^n / small t n = 3*5^n by unfold small; field_simp] at hu
  have hl := Real.log_le_log (by positivity) hu
  rw [Real.log_pow,Real.log_mul hC.ne' (by positivity),Real.log_rpow (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  linarith [(div_lt_iff₀ hg).mp hn]

lemma rate_gap (ht : 0 < t) (h' : t ≤ 1/25) : similarityValue t < cloudRate := by
  have hh : Real.log 3 < 2 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ)<2^2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hl : 2*Real.log 5 ≤ -Real.log t := by
    have hl := Real.log_le_log ht h'
    rw [show (1:ℝ)/25 = ((5:ℝ)^2)⁻¹ by norm_num,Real.log_inv,Real.log_pow] at hl
    push_cast at hl
    linarith
  apply (div_lt_div_iff₀ (lt_of_lt_of_le (by linarith [log₅]) hl) log₅).mpr
  linarith [mul_lt_mul_of_pos_right hh log₅,mul_le_mul_of_nonneg_left hl log₂.le]

end RotationClouds

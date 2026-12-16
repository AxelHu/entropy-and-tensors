import OscillatingBox.Dimensions

/-! Passing the power estimates to upper and lower box dimensions. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {E : Type*} [MetricSpace E] {K : Set E}

lemma Regular.log_at_least (h : Regular K) {n m : ℕ}
    (h₀ : ((2^m:ℕ):ℕ∞) ≤ externalCoveringNumber (radius n) K) :
    (m:ℝ) * Real.log 2 ≤ Real.log (N K (s n)) := by
  rw [← h.cast_N] at h₀
  have hk : 2^m ≤ N K (s n) := by exact_mod_cast h₀
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hk)

lemma Regular.large (h : Regular K)
    (h₀ : ∀ j, let r := exponent j
       ((2^(4*r):ℕ):ℕ∞) ≤ externalCoveringNumber (radius (3*r+4)) K) :
    4/3 ≤ upperBox K := by
  apply le_of_forall_lt_imp_le_of_dense
  intro d hd
  have hp : 0 < 4-3*d := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (4*d/(4-3*d))
  apply le_limsup_of_frequently_le _ h.profile_above
  apply dyadic_frequent
  intro m
  let r := exponent (m+k)
  have hr : m+k+4 ≤ r := exp_ge _
  refine ⟨3*r+4,by omega,?_⟩
  have hh : 4*d < (r:ℝ)*(4-3*d) :=
    (div_lt_iff₀ hp).mp (hk.trans_le (Nat.cast_le.mpr (by omega)))
  have hs : d * (↑(3*r+4:ℕ) * Real.log 2) ≤ ↑(4*r:ℕ) * Real.log 2 := by
    push_cast
    linarith [mul_lt_mul_of_pos_right hh log_two]
  rw [profile,log_s]
  exact (le_div_iff₀ (mul_pos (by positivity) log_two)).mpr
    (hs.trans (h.log_at_least (h₀ (m+k))))

lemma small {d : ℝ}
    (h₀ : ∀ j, let r := exponent j
       Real.log (N K (s (r^2))) ≤ (d*(r:ℝ)^2 + 33*r) * Real.log 2) :
    lower K ≤ d := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro u hu
  have hp : 0 < u-d := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (33/(u-d))
  apply liminf_le_of_frequently_le _ (profile_below K)
  apply dyadic_frequent
  intro m
  let r := exponent (m+k)
  have hr : m+k+4 ≤ r := exp_ge _
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨r^2,le_trans (show m ≤ r by omega) (Nat.le_self_pow (by decide) _),?_⟩
  have h₁ : 33 < (r:ℝ)*(u-d) :=
    (div_lt_iff₀ hp).mp (hk.trans_le (Nat.cast_le.mpr (by omega)))
  have h₂ : d*(r:ℝ)^2 + 33*r ≤ u*(r:ℝ)^2 := by
    linarith [mul_lt_mul_of_pos_right h₁ hr']
  rw [profile,log_s,Nat.cast_pow]
  apply (div_le_iff₀ (mul_pos (by positivity) log_two)).mpr
  rw [← mul_assoc]
  exact (h₀ (m+k)).trans (mul_le_mul_of_nonneg_right h₂ log_two.le)

end OscillatingBox

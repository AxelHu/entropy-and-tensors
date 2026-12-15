import ReuleauxGaps.Limit

/-! A genuine Hardy obstruction for the difference of the chord kernels. -/
noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter
variable {f : ℝ → ℝ} {a b x : ℝ}

lemma truncated (ha : 0 < a) (hb : b < 0.002)
    (hx : x ∈ Icc a b) (hc : ContinuousOn f strip)
    (hp : ∀ t ∈ strip, 0 ≤ f t)
    (hi : IntegrableOn (fun t => W x t*f t) (Ioc a b)) :
    7/25 * test f a b x ≤ ∫ t in a..b, W x t*f t := by
  have sub : Icc a b ⊆ strip := fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have il : IntervalIntegrable (fun t => W x t*f t) volume a x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
      (hi.mono_set (fun _ ht => ⟨ht.1,ht.2.trans hx.2⟩))
  have ir : IntervalIntegrable (fun t => W x t*f t) volume x b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2).mpr
      (hi.mono_set (fun _ ht => ⟨hx.1.trans_lt ht.1,ht.2⟩))
  have hl (t : ℝ) (ht : t ∈ Icc a b) :
      7/25 * min x t/t^2*f t ≤ W x t*f t :=
    mul_le_mul_of_nonneg_right (local_kernel (sub hx).1 (sub hx).2.le
       (sub ht).1 (sub ht).2.le) (hp t (sub ht))
  rw [← intervalIntegral.integral_add_adjacent_intervals il ir,
      test, mul_add, ← mul_assoc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
  refine add_le_add (intervalIntegral.integral_mono_on hx.1 ?_ il ?_)
      (intervalIntegral.integral_mono_on hx.2 ?_ ir ?_)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1]
    have h : Icc a x ⊆ strip := fun _ ht => sub ⟨ht.1,ht.2.trans hx.2⟩
    exact continuousOn_const.mul ((hc.mono h).div continuousOn_id (fun _ ht => (h ht).1.ne'))
  · intro t ht
    have h := hl t ⟨ht.1,ht.2.trans hx.2⟩
    rw [min_eq_right ht.2] at h
    have hp' := ha.trans_le ht.1
    convert h using 1
    field_simp
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.2]
    have h : Icc x b ⊆ strip := fun _ ht => sub ⟨hx.1.trans ht.1,ht.2⟩
    exact continuousOn_const.mul ((hc.mono h).div (continuousOn_id.pow 2)
      (fun _ ht => pow_ne_zero 2 (h ht).1.ne'))
  · intro t ht
    have h := hl t ⟨hx.1.trans ht.1,ht.2⟩
    rw [min_eq_left ht.1] at h
    convert h using 1
    ring

lemma integrated (ha : 0 < a) (hab : a ≤ b) (hb : b < 0.002)
    (hx : x ∈ Icc a b) (hc : ContinuousOn f strip)
    (hp : ∀ t ∈ half, 0 ≤ f t)
    (hi : Integrable (fun t => W x t*f t) area) :
    7/25 * test f a b x ≤ ∫ t, W x t*f t ∂area := by
  have sub : Ioc a b ⊆ half := fun _ ht => strip_half ⟨ha.trans ht.1,ht.2.trans_lt hb⟩
  have hi' : IntegrableOn (fun t => W x t*f t) (Ioc a b) :=
    hi.mono_measure (Measure.restrict_mono_set volume sub)
  refine (truncated ha hb hx hc (fun _ ht => hp _ (strip_half ht)) hi').trans ?_
  rw [intervalIntegral.integral_of_le hab]
  have hn : 0 ≤ᵐ[area] (fun t => W x t*f t) := by
    filter_upwards [ae_half] with t ht
    exact mul_nonneg (W_pos (ha.trans_le hx.1) (hx.2.trans hb.le) ⟨ht.1,ht.2.le⟩).le (hp t ht)
  have h := setIntegral_le_integral (s:=Ioc a b) hi hn
  unfold area at h
  rwa [Measure.restrict_restrict_of_subset sub] at h

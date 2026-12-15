import ReuleauxGaps.Oscillation

/-! An integrable endpoint row forces zero endpoint value. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter Topology

lemma singular (s : ℝ) (hs : s ∈ strip) : 1 ≤ 5*s*B 0 s := by
  have h := local_kernel hs.1 hs.2.le hs.1 hs.2.le
  rw [min_self,W] at h
  have hp := hs.1
  field_simp at h
  nlinarith [mul_nonneg hp.le (B_nonneg s s)]

lemma endpoint {f : ℝ → ℝ} (h0 : Integrable (fun t => B 0 t*f t) area)
    (hi : ∀ s ∈ half, Integrable (fun t => B s t*f t) area)
    (h1 : ∀ s ∈ half, f s + (∫ t, B s t * f t ∂area) = 1) :
    (∫ t, B 0 t*f t ∂area) = 1 := by
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ strip := Ioo_mem_nhdsGT (by norm_num)
  have h : Tendsto (fun s => ∫ t, B s t * f t ∂area) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t, B 0 t * f t ∂area)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => |B 0 t * f t|)
    · exact hs.mono (fun s hx => (hi s (strip_half hx)).aestronglyMeasurable)
    · filter_upwards [hs] with s hx
      filter_upwards [ae_half] with t ht
      have h' := W_pos hx.1 hx.2.le ⟨ht.1,ht.2.le⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (B_nonneg s t),
        abs_of_nonneg (B_nonneg 0 t)]
      exact mul_le_mul_of_nonneg_right (sub_nonneg.mp h'.le) (abs_nonneg _)
    · exact h0.abs
    · filter_upwards [ae_half] with t ht
      exact tendsto_nhdsWithin_of_tendsto_nhds ((B_cont_zero ht).tendsto.mul_const (f t))
  let v := strip.indicator f
  have hl : Tendsto v (𝓝[>] 0) (𝓝 (1-∫ t, B 0 t*f t ∂area)) := by
    apply (h.const_sub 1).congr'
    filter_upwards [hs] with s hx
    dsimp [v]
    rw [indicator_of_mem hx]
    linarith [h1 s (strip_half hx)]
  refine (sub_eq_zero.mp (pole h0 hl ?_)).symm
  intro x hx
  dsimp [v]
  rw [abs_mul,abs_of_nonneg (B_nonneg 0 x),← mul_assoc]
  by_cases h : x ∈ strip
  · rw [indicator_of_mem h]
    exact le_mul_of_one_le_left (abs_nonneg _) (singular x h)
  · rw [indicator_of_notMem h,abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith [hx.1]) (B_nonneg _ _)) (abs_nonneg _)

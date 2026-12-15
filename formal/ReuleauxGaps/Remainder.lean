import ReuleauxGaps.Explosion

/-! The contribution from the complementary arc is harmless. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter Topology

lemma abs_int {s : ℝ} (hs : s ∈ strip) {f : ℝ → ℝ}
    (hi : Integrable (fun t => W s t * f t) area) :
    Integrable (fun t => W s t * |f t|) area := by
  apply hi.abs.congr
  filter_upwards [ae_half] with t ht
  rw [abs_mul,abs_of_pos (W_pos hs.1 hs.2.le ⟨ht.1,ht.2.le⟩)]

lemma W_remote {P : ℝ → ℝ}
    (hb : ∀ s ∈ half, 1/5 ≤ s^2*P s ∧ s^2*P s ≤ 3/5)
    (ha : Narrow (scaled P))
    {s t b : ℝ} (hs : s ∈ strip) (ht : t ∈ half) (hv : 0 < b) (hl : b ≤ t) :
    W s t ≤ 3 / b^2 * s := by
  have hp : 0 < P t := by
    by_contra! h
    linarith [(hb t ht).1,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h]
  have hu := hs.1
  have h := (le_abs_self _).trans (ha.small _ (strip_half hs) _ ht)
  unfold scaled at h
  rw [div_le_iff₀ (by positivity)] at h
  have h2 : b^2 * P t ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le hl 2) hp.le).trans
      ((hb t ht).2.trans (by norm_num))
  refine h.trans ?_
  field_simp
  linarith

lemma remainder {P f : ℝ → ℝ}
    (hb : ∀ s ∈ half, 1/5 ≤ s^2*P s ∧ s^2*P s ≤ 3/5)
    (ha : Narrow (scaled P))
    (hf : Integrable f area)
    {s b c : ℝ} (hs : s ∈ strip) (hv : 0 < b) (hc : |c| = 1)
    (hsgn : ∀ t ∈ Ioo 0 b, |f t| = c*f t)
    (hi : Integrable (fun t => W s t*f t) area)
    (he : f s = ∫ t, W s t * f t ∂area) :
    boundRow f s ≤ |f s| + 6/b^2 * s * ∫ t, |f t| ∂area := by
  have h2 := (hi.const_mul c).add (hf.abs.const_mul (6/b^2 * s))
  have h : boundRow f s ≤ c*f s + 6/b^2 * s * ∫ t, |f t| ∂area := by
    unfold boundRow
    rw [he,← integral_const_mul,← integral_const_mul,← integral_add
      (hi.const_mul c) (hf.abs.const_mul (6/b^2*s))]
    apply integral_mono_ae (abs_int hs hi) h2
    filter_upwards [ae_half] with t ht
    dsimp only [Pi.add_apply]
    have wp := (W_pos hs.1 hs.2.le ⟨ht.1,ht.2.le⟩).le
    have hp := hs.1
    have hn : 0 ≤ 6/b^2*s*|f t| := by positivity
    by_cases hl : t < b
    · have h := hsgn t ⟨ht.1,hl⟩
      rw [show W s t * |f t| = c*(W s t * f t) by rw [h];ring]
      exact le_add_of_nonneg_right hn
    have h' : -(c*f t) ≤ |f t| := by
      calc
        _ ≤ |c*f t| := neg_le_abs _
        _ = |f t| := by rw [abs_mul,hc,one_mul]
    have h3 := mul_le_mul_of_nonneg_left h' wp
    have h4 := mul_le_mul_of_nonneg_right
      (W_remote hb ha hs ht hv (not_lt.mp hl)) (abs_nonneg (f t))
    rw [show 6/b^2 = 2*(3/b^2) by ring]
    linarith only [h3,h4]
  refine h.trans (add_le_add_left ?_ _)
  calc
    _ ≤ |c*f s| := le_abs_self _
    _ = |f s| := by rw [abs_mul,hc,one_mul]

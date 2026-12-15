import ReuleauxGaps.Band

/-! No signed chord profile integrable with the extra weight t⁻². -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter

def scaled (P : ℝ → ℝ) (s t : ℝ) := W s t / (s*P t)

theorem not_integrable {P f : ℝ → ℝ} (hm : Measurable f)
    (hp : Measurable P) (hb : ∀ s ∈ half, 1/5 ≤ s^2*P s ∧ s^2*P s ≤ 3/5)
    (ha : Narrow (scaled P))
    (he : ∀ s ∈ half, f s = ∫ t, W s t * f t ∂area)
    (h1 : ∀ s ∈ half, f s + (∫ t, B s t * f t ∂area) = 1) :
    ¬ Integrable (fun t => f t / t^2) area := by
  intro hi
  have pos (s : ℝ) (hs : s ∈ half) : 0 < P s := by
    by_contra! hn
    linarith [(hb s hs).1,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hn]
  let u := fun s => P s * f s
  have mu : Measurable u := hp.mul hm
  have iu : Integrable u area := by
    have mm : Measurable (fun t => t^2 * P t) := (measurable_id.pow_const 2).mul hp
    have hbound : ∀ᵐ t ∂area, ‖t^2 * P t‖ ≤ 3/5 := by
      filter_upwards [ae_half] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (pos t ht).le)]
      exact (hb t ht).2
    apply (hi.mul_bdd mm.aestronglyMeasurable hbound).congr
    filter_upwards [ae_half] with t ht
    have hh := ht.1
    unfold u; field_simp
  have ma : Measurable (Function.uncurry (scaled P)) := by
    have mm : Measurable (fun z : ℝ × ℝ => W z.1 z.2) := by
      unfold W B K D r d;fun_prop
    exact mm.div (measurable_fst.mul (hp.comp measurable_snd))
  have eq (s : ℝ) (hs : s ∈ half) : (∫ t, scaled P s t*u t ∂area) = f s / s := by
    rw [he s hs,← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_half] with t ht
    have pp := pos t ht
    have sp := hs.1
    dsimp [u,scaled]
    field_simp
  have hz : (∫ s, u s ∂area) = 0 := by
    apply mean_zero mu iu ma ha.small ha.limit
    intro s hs
    have sp := hs.1
    rw [eq s hs]
    dsimp [u]
    rw [abs_div, abs_of_pos sp, abs_mul, abs_of_pos (pos s hs), div_le_iff₀ sp]
    nlinarith [mul_le_mul_of_nonneg_right (hb s hs).1 (abs_nonneg (f s))]
  have hu : u =ᵐ[area] 0 := by
    apply energy mu iu ma ha.small ha.symm hz
    intro s hs
    have sp := hs.1
    rw [eq s hs]
    dsimp [u,cost]
    have hnn := mul_nonneg (pos s hs).le (sq_nonneg (f s))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (hb s hs).2 hnn]
  have hf : f =ᵐ[area] 0 := by
    filter_upwards [hu,ae_half] with t h ht
    exact (mul_eq_zero.mp h).resolve_left (pos t ht).ne'
  have zero (A : ℝ → ℝ) : (∫ t, A t * f t ∂area) = 0 := by
    have h : (fun t => A t * f t) =ᵐ[area] 0 := by
      filter_upwards [hf] with t ht
      simp [ht]
    rw [integral_congr_ae h]
    simp
  have hq := strip_half (show (0.001 : ℝ) ∈ strip from ⟨by norm_num, by norm_num⟩)
  have h := h1 _ hq
  rw [he _ hq,zero,zero] at h
  norm_num at h

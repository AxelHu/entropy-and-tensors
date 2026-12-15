import ReuleauxGaps.Signed

/-! Absolute row values grow faster than the linear term. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter Topology
variable {P f : ℝ → ℝ}

def boundRow (f : ℝ → ℝ) (s : ℝ) := ∫ t, W s t * |f t| ∂area

lemma row_grows (hm : Measurable f)
    (hb : ∀ s ∈ half, 1/5 ≤ s^2*P s ∧ s^2*P s ≤ 3/5)
    (ha : Narrow (scaled P))
    (hi : ∀ s ∈ strip, Integrable (fun t => W s t * |f t|) area)
    (hn : ¬ Integrable (fun t => f t / t^2) area) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), M*s < boundRow f s := by
  have pos (s : ℝ) (hs : s ∈ half) : 0 < P s := by
    by_contra! h
    linarith [(hb s hs).1,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h]
  by_contra h
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ strip := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨z,hz,hh⟩ := exists_seq_forall_of_frequently ((not_eventually.mp h).and_eventually he)
  have h1 (n : ℕ) : z n ∈ strip := (hh n).2
  let H := fun (n : ℕ) (t : ℝ) => W (z n) t * |f t| / (M*z n)
  let G := fun t : ℝ => P t * |f t| / M
  have h2 : Integrable G area := by
    apply (fatou_one (f:=H) (fun n => (hi _ (h1 n)).div_const _) _ _ _ _).1
    · intro n
      filter_upwards [ae_half] with t ht
      have hv := W_pos (h1 n).1 (h1 n).2.le ⟨ht.1,ht.2.le⟩
      have hs := (h1 n).1
      change 0 ≤ W (z n) t * |f t| / (M*z n)
      positivity
    · filter_upwards [ae_half] with t ht
      have hp := pos t ht
      change 0 ≤ P t * |f t| / M
      positivity
    · intro n
      have hs := (h1 n).1
      dsimp [H]
      rw [integral_div,div_le_one (by positivity)]
      exact not_lt.mp (hh n).1
    · filter_upwards [ae_half] with t ht
      have hp := pos t ht
      have hlim := ((ha.limit _ ht).comp hz).mul_const (G t)
      rw [one_mul] at hlim
      refine hlim.congr ?_
      intro n
      have hs := (h1 n).1
      dsimp [G,H,scaled]
      field_simp
  apply hn
  have m : Measurable (fun t : ℝ => f t/t^2) := hm.div (measurable_id.pow_const 2)
  apply (h2.const_mul (5*M)).mono' m.aestronglyMeasurable
  filter_upwards [ae_half] with t ht
  have ht' := ht.1
  dsimp [G]
  rw [abs_div, abs_of_nonneg (sq_nonneg t)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (hb t ht).1 (abs_nonneg (f t))]

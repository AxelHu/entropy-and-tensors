import ReuleauxGaps.Compare

/-! The half-arc Fredholm equation cannot hold for a nonnegative profile. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter

theorem no_positive_density {f : ℝ → ℝ} (hc : ContinuousOn f strip)
    (hi : ∀ s ∈ strip, Integrable (fun t => B s t*f t) area)
    (he : ∀ s ∈ strip, f s+(∫ t, B s t*f t ∂area)=1)
    (hp : ∀ t ∈ half, 0 ≤ f t) : False := by
  obtain ⟨h0,h1⟩ := corner_bound hp hi he
  have hw (x : ℝ) (hx : x ∈ strip) : Integrable (fun t => W x t*f t) area := by
    simpa only [W, sub_mul, Pi.sub_def] using h0.sub (hi x hx)
  have hh (x : ℝ) (hx : x ∈ strip) : (∫ t, W x t*f t ∂area) ≤ f x := by
    simp only [W,sub_mul]
    rw [integral_sub h0 (hi x hx)]
    linarith [he x hx]
  have pos (x : ℝ) (hx : x ∈ strip) : 0 < f x := by
    refine (hp x (strip_half hx)).lt_of_ne ?_
    intro hz
    have hn : 0 ≤ᵐ[area] (fun t => W x t*f t) := by
      filter_upwards [ae_half] with t ht
      exact mul_nonneg (W_pos hx.1 hx.2.le ⟨ht.1,ht.2.le⟩).le (hp t ht)
    have hwi : (∫ t, W x t*f t ∂area) = 0 :=
      le_antisymm ((hh x hx).trans_eq hz.symm) (integral_nonneg_of_ae hn)
    have hw0 := (integral_eq_zero_iff_of_nonneg_ae hn (hw x hx)).mp hwi
    have hz' : (fun t => B x t*f t) =ᵐ[area] 0 := by
      filter_upwards [ae_half,hw0] with t ht heq
      have h := (W_pos hx.1 hx.2.le ⟨ht.1,ht.2.le⟩).ne'
      change W x t*f t = 0 at heq
      simp [(mul_eq_zero.mp heq).resolve_left h]
    have ht := integral_congr_ae hz'
    simp only [Pi.zero_apply,integral_zero] at ht
    linarith [he x hx]
  apply no_positive_test (l:=0.002) (c:=7/25) (by norm_num) hc pos (by norm_num)
  intro a b ha hab hb x hx
  have hxs : x ∈ strip := ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  exact (integrated ha hab.le hb hx hc hp (hw x hxs)).trans (hh x hxs)

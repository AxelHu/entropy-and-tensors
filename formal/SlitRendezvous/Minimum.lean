import SlitRendezvous.Wave

/-! An interior atom cannot reverse the sign of the minimizing potential. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace SlitRendezvous
set_option maxHeartbeats 1200000
variable {a b c t u s d p q : ℝ} {g f : ℝ → ℝ}

def back (g : ℝ → ℝ) (c a p s : ℝ) :=
  (∫ t in (0:ℝ)..c, crest (t-s) * g t) - crest (a-s) * p
def phi (g : ℝ → ℝ) (c : ℝ) :=
  ∫ t in (0:ℝ)..c, wave t * g t

structure Rising (g : ℝ → ℝ) (c : ℝ) : Prop where
  cont : Continuous g
  strict : StrictMonoOn g (Icc 0 c)
  top : 0 < g c

lemma back_zero (hc : 0 < c) (hb : 0 < b) (hm : phi g c = wave b * q) :
    back g c b q 0 = 0 := by
  unfold back
  rw [sub_zero,crest_up hb.le]
  refine sub_eq_zero.mpr (Eq.trans (b := phi g c) ?_ hm)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hc.le] at ht
  simp only [sub_zero,crest_up ht.1]

lemma neg_pos_det {u : ℝ} (hc : c < π) (hg : Rising g c)
    (hu : u ∈ Ioo 0 c) (he : g u = 0)
    (hs : 0 < s) :
    ∀ t ∈ Icc 0 c, (crest (u-s) * wave t * g t) ≤ (wave u * crest (t-s) * g t) := by
  intro t ht
  have hu' := Ioo_subset_Icc_self hu
  rcases le_total t u with h|h
  · apply mul_le_mul_of_nonpos_right
    · rw [mul_comm (wave u)]
      exact crest_cross hs ht.1 h (hu.2.trans hc)
    · exact (hg.strict.monotoneOn ht hu' h).trans he.le
  · apply mul_le_mul_of_nonneg_right
    · rw [mul_comm (wave u)]
      exact crest_cross hs hu.1.le h (ht.2.trans_lt hc)
    · exact he.ge.trans (hg.strict.monotoneOn hu' ht h)

theorem back_min_pos (hb : 0 < b) (hbc : b < c) (hc : c < π)
    (hq : 0 < q) (hg : Rising g c) (hgb : g b < 0)
    (hm : phi g c = wave b * q) (hs : 0 < s) (hsc : s < c) :
    0 < back g c b q s := by
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hbc.le hg.cont.continuousOn
    (show (0:ℝ) ∈ Icc (g b) (g c) from ⟨hgb.le,hg.top.le⟩)
  have hbu : b < u := hu.1.lt_of_ne (by intro h;rw [← h] at he;linarith)
  have huc : u < c := hu.2.lt_of_ne (by intro h;rw [h] at he;linarith [hg.top])
  have hu0 := hb.trans hbu
  have hp := wave_pos hu0 (huc.trans hc)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun t => crest (u-s) * (wave t * g t)) (g:=fun t => wave u * (crest (t-s) * g t))
    (hb.trans hbc) (by have := hg.cont;fun_prop) (by have := hg.cont;fun_prop)
    (by
      intro t ht
      simp only [← mul_assoc]
      exact neg_pos_det hc hg ⟨hu0,huc⟩ he hs t (Ioc_subset_Icc_self ht))
    (by
      refine ⟨c, right_mem_Icc.mpr (hb.trans hbc).le, ?_⟩
      simp only [← mul_assoc]
      rw [mul_comm (wave u)]
      exact mul_lt_mul_of_pos_right (crest_rise hs hu0 huc hc hsc) hg.top)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hlt
  unfold phi at hm
  rw [hm] at hlt
  have hq' := mul_le_mul_of_nonneg_right (crest_cross hs hb.le hbu.le (huc.trans hc)) hq.le
  unfold back
  refine sub_pos.mpr (lt_of_mul_lt_mul_left ?_ hp.le)
  linarith

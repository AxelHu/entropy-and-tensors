import SlitRendezvous.Minimum

/-! The maximizing contact must have a unique internal change of sign. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace SlitRendezvous
set_option maxHeartbeats 1200000
variable {a b c t u s d p q : ℝ} {g f : ℝ → ℝ}

def amoment (g : ℝ → ℝ) (b c : ℝ) :=
  ∫ t in b..c, wave (c-t) * g t
def jmoment (g : ℝ → ℝ) (b c : ℝ) :=
  ∫ t in b..c, cos ((c-t)/2) * g t

lemma rising_negative (hb : 0 < b) (hbc : b < c) (hc : c < π)
    (hg : Rising g c) (hz : amoment g b c = 0) : g b < 0 := by
  by_contra! h
  have hi : Continuous (fun t => wave (c-t) * g t) := by have := hg.cont; fun_prop
  have hn : 0 < amoment g b c := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hi.intervalIntegrable b c) _ hbc
    intro t ht
    have hbt := hb.trans ht.1
    have h₁ := hg.strict (show b ∈ Icc 0 c from ⟨hb.le,hbc.le⟩)
      (show t ∈ Icc 0 c from ⟨hbt.le,ht.2.le⟩) ht.1
    exact mul_pos (wave_pos (by linarith [ht.2]) (by linarith)) (h.trans_lt h₁)
  linarith

lemma rising_zero (hb : 0 < b) (hbc : b < c) (hc : c < π)
    (hg : Rising g c) (hz : amoment g b c = 0) : ∃ u ∈ Ioo b c, g u = 0 := by
  have hn := rising_negative hb hbc hc hg hz
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hbc.le hg.cont.continuousOn
    (show (0:ℝ) ∈ Icc (g b) (g c) from ⟨hn.le,hg.top.le⟩)
  refine ⟨u,⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩,he⟩
  · intro h;rw [← h] at he;linarith
  · intro h;rw [h] at he;linarith [hg.top]

lemma max_det (hb : 0 < b) (hc : c < π) (hg : Rising g c)
    (hu : u ∈ Ioo b c) (he : g u = 0)
    (hs : s < c) :
    ∀ t ∈ Icc b c,
      wave (c-u) * crest (s-t) * g t ≤ crest (s-u) * wave (c-t) * g t := by
  intro t ht
  have hu' : u ∈ Icc 0 c := ⟨(hb.trans hu.1).le,hu.2.le⟩
  have ht' : t ∈ Icc 0 c := ⟨hb.le.trans ht.1,ht.2⟩
  rcases le_total t u with h|h
  · apply mul_le_mul_of_nonpos_right
    · rw [mul_comm (wave (c-u))]
      have h₁ := crest_cross (s:=c-s) (u:=c-t) (t:=c-u) (by linarith)
        (by linarith [hu.2]) (by linarith) (by linarith [ht'.1])
      rwa [show c-u-(c-s)=s-u by ring,show c-t-(c-s)=s-t by ring] at h₁
    · exact (hg.strict.monotoneOn ht' hu' h).trans he.le
  · apply mul_le_mul_of_nonneg_right
    · rw [mul_comm (wave (c-u))]
      have h₁ := crest_cross (s:=c-s) (u:=c-u) (t:=c-t) (by linarith)
        (by linarith [ht.2]) (by linarith) (by linarith [hu'.1])
      rwa [show c-u-(c-s)=s-u by ring,show c-t-(c-s)=s-t by ring] at h₁
    · exact he.ge.trans (hg.strict.monotoneOn hu' ht' h)

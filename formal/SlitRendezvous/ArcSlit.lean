import SlitRendezvous.Bridge
import SlitRendezvous.Faces
import Mathlib.Analysis.Real.Pi.Bounds

/-! Strict increase, starting from the two moment equations and the signed-column system. -/
noncomputable section
open MeasureTheory Set Real
namespace SlitRendezvous
set_option maxHeartbeats 1300000
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
variable {p q : Law E} {r s L b c : ℝ}


theorem ArcPair.saddle (a : ArcPair p q r s b c) (hb : 0 < b) (hbc : b < c)
    (hc : c < π) : Saddle p q r s where
  low x := by
    have h := a.lower hb hbc hc x
    split at h
    · exact h.ge
    exact h.le
  high x := by
    have h := a.upper hb hbc hc x
    split at h
    · exact h.le
    exact h.le
  onMin x hx := by
    have h := a.lower hb hbc hc x
    rwa [if_pos (a.right x hx)] at h
  onMax x hx := by
    have h := a.upper hb hbc hc x
    rwa [if_pos (a.left x hx)] at h

theorem ArcPair.level (a : ArcPair p q r s b c) (hb : 0 < b) (hbc : b < c)
    (hc : c < π) (x : E) :
    (pot p x = r ↔ a.t x = b ∨ c ≤ a.t x) ∧
    (pot q x = s ↔ a.t x = 0 ∨ c ≤ a.t x) := by
  have l := a.lower hb hbc hc x
  have u := a.upper hb hbc hc x
  constructor
  · split at l
    · exact iff_of_true l (by assumption)
    exact iff_of_false l.ne' (by assumption)
  split at u
  · exact iff_of_true u (by assumption)
  exact iff_of_false u.ne (by assumption)

variable [BorelSpace E] [CompactSpace E]

theorem arc_slit {K : Set E} {poles : Fin 6 → E}
    (a : ArcPair p q r s b c) (hb : b ∈ Icc (1/10^10 : ℝ) (5/10^9))
    (hc : c ∈ Icc (8168/10^7 : ℝ) (8171/10^7)) (hl : L ∈ Icc (0:ℝ) (11/10))
    (h : Respond K p q poles r L b c) (hK : IsClosed K)
    (ha : ∀ x, a.t x = 0 ∨ c ≤ a.t x → x ∈ K)
    (hq : ∀ i, 0 < touched q (poles i)) (hm : ∃ i, poles i ∉ K) :
    price (Set.univ : Set E) = r ∧ s = r ∧ price (Set.univ : Set E) < price K := by
  have hs := Scale.table hb hc hl
  have hc' : c < π := by linarith [hs.thin,Real.pi_gt_three]
  have hbc : b < c := by linarith [hb.2,hc.1]
  obtain ⟨i,hi⟩ := hm
  exact slit h hs hK (fun x hx => ha x (a.left x hx))
    (a.saddle hs.bp hbc hc') ⟨i,hi,hq i⟩

import SlitRendezvous.Slit
import SlitRendezvous.Maximum

/-! The signed moment constraints suffice for the two-player saddle and exact contacts. -/
noncomputable section
open MeasureTheory Set Real
namespace SlitRendezvous
set_option maxHeartbeats 1300000
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
variable {p q : Law E} {r s L b c : ℝ}


lemma back_stop {g : ℝ → ℝ} {a t : ℝ} (hc : 0 < c)
    (h : a ≤ c) (ht : c ≤ s) : back g c a t s = 0 := by
  rw [back,past_zero hc.le ht,crest_flat (sub_nonpos.mpr (h.trans ht)),zero_mul,sub_zero]

/-- The unnormalized atom sizes are P,Q; the actual probability measures are p,q.
The coordinate is distance along the circular arc to the nearer vertex. -/
structure ArcPair (p q : Law E) (r s b c : ℝ) where
  t : E → ℝ
  ht : ∀ x, 0 ≤ t x
  left : ∀ x ∈ (p:Measure E).support, t x = 0 ∨ c ≤ t x
  right : ∀ x ∈ (q:Measure E).support, t x = b ∨ c ≤ t x
  P : ℝ
  Q : ℝ
  qpos : 0 < Q
  f : ℝ → ℝ
  g : ℝ → ℝ
  rf : Rising f c
  rg : Rising g c
  neg : g b < 0
  J : jmoment f b c = P
  A : amoment f b c = 0
  B : phi g c = wave b * Q
  Z : ℝ
  Y : ℝ
  zp : 0 < Z
  yp : 0 < Y
  eq₁ : ∀ x, Z * (r - pot p x) = back f c c P (t x)
  eq₂ : ∀ x, Y * (s - pot q x) = back g c b Q (t x)

namespace ArcPair

theorem lower (a : ArcPair p q r s b c) (hb : 0 < b) (hbc : b < c)
    (hc : c < π) (x : E) :
    (if a.t x = b ∨ c ≤ a.t x then pot p x = r else r < pot p x) := by
  have h := a.eq₁ x
  have h' := a.zp
  split
  next hh =>
    have h₀ : back a.f c c a.P (a.t x) = 0 := by
      rcases hh with h₁|h₁
      · rw [h₁]; exact back_max_zero hb hbc a.rf a.A a.J
      exact back_stop (hb.trans hbc) le_rfl h₁
    rw [h₀] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h'.ne')).symm
  next hh =>
    push Not at hh
    rw [← sub_neg]
    apply neg_of_mul_neg_right _ h'.le
    rw [h]
    exact back_max_neg hb hbc hc a.rf a.A a.J (a.ht x) hh.2 hh.1

theorem upper (a : ArcPair p q r s b c) (hb : 0 < b) (hbc : b < c)
    (hc : c < π) (x : E) :
    (if a.t x = 0 ∨ c ≤ a.t x then pot q x = s else pot q x < s) := by
  have h := a.eq₂ x
  have h' := a.yp
  split
  next hh =>
    have h₀ : back a.g c b a.Q (a.t x) = 0 := by
      rcases hh with h₁|h₁
      · rw [h₁]; exact back_zero (hb.trans hbc) hb a.B
      exact back_stop (hb.trans hbc) hbc.le h₁
    rw [h₀] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h'.ne')).symm
  next hh =>
    push Not at hh
    rw [← sub_pos,← mul_pos_iff_of_pos_left h',h]
    exact back_min_pos hb hbc hc a.qpos a.rg a.neg a.B ((a.ht x).lt_of_ne hh.1.symm) hh.2

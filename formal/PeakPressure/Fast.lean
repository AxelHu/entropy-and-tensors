import PeakPressure.Bands

/-! SOSC: every synchronous family with A ≤ B contributes its full transverse lower bound. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

open Filter

def ample (K : Set (ℝ × ℝ)) (d : ℝ) : Prop :=
  ∃ T : ℝ, ∀ e : ℝ, T ≤ e →
    ∃ P : Finset (ℝ × ℝ), thin P e ∧ (∀ p ∈ P, p ∈ K) ∧ dy (d*e) ≤ (P.card:ℝ)

def lower (K : Set (ℝ × ℝ)) (s : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t < s → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → packed K n (t*n)

theorem buffer_eps {t B G : ℝ} (ht : 0 ≤ t) (he : t*B < G) :
    ∃ e : ℝ, 0 < e ∧ t*(B+e) < G := by
  refine ⟨(G-t*B)/(t+1),div_pos (sub_pos.mpr he) (by positivity), ?_⟩
  have h₁ := div_pos (sub_pos.mpr he) (show 0 < t+1 by positivity)
  have h₂ := div_mul_cancel₀ (G-t*B) (show t+1 ≠ 0 by positivity)
  linarith

namespace Family
variable {L : Family ι} {K U : Set (ℝ × ℝ)} {H : List ι} {g J A B h d R l : ℝ}
    {k : ℕ}

theorem repeated_lower (hu : L.closedUnder U) (hs : L.splits U) (cur : L.closedUnder K)
    (hmark : L.marker K U H g) (hg : 0 < g)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (W : Finset (List ι))
    (hW : ∀ w ∈ W, w.length = k ∧ total L.A w = A ∧ total L.B w = B)
    (hslow : A ≤ B) (hB : 0 < B) (hh : dy h ≤ (W.card:ℝ))
    (hd : 0 ≤ d) (hx : ample K d) : lower K ((h+d*(B-A))/B) := by
  intro t ht hgap
  obtain ⟨e,he,h₀⟩ := buffer_eps ht ((lt_div_iff₀ hB).mp hgap)
  obtain ⟨T,hT⟩ := hx
  refine tail_bands (P:=fun n => packed K n (t*n)) (add_pos hB he) ?_
  filter_upwards [buffer_scale he hg B J k,pay_scale ht h₀ k,
    strip_scale he hslow (total L.A H) T] with m hm h₁ h₂
  intro n hn hn'
  obtain ⟨V,hv,hV⟩ := repeat_family W hW m
  obtain ⟨h₃,h₄⟩ := h₂ n hn
  obtain ⟨P,hP,hK,hc⟩ := hT _ h₃
  obtain ⟨Q,hQ,hK',hcount⟩ := lower_count hu hs cur hmark hg hj hJ V hV
    (mul_le_mul_of_nonneg_left hslow (Nat.cast_nonneg m)) (hm n hn) hP hK
  rw [hv] at hcount
  exact ⟨Q,hQ,hK',numeric_lower hcount hh
    ((dy_mono (mul_le_mul_of_nonneg_left h₄ hd)).trans hc) (h₁ n hn')⟩

theorem sosc_lower (ha : ∀ i, l ≤ L.A i) (hb : ∀ i, l ≤ L.B i) (hl : 0 < l)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (hR : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ R)
    (cur : L.continues K) (inK : L.closedUnder K)
    (hu : IsOpen U) (hit : (K ∩ U).Nonempty) (inU : L.closedUnder U) (hs : L.splits U)
    (W : Finset (List ι))
    (hW : ∀ w ∈ W, w.length = k ∧ total L.A w = A ∧ total L.B w = B)
    (hslow : A ≤ B) (hB : 0 < B) (hh : dy h ≤ (W.card:ℝ))
    (hd : 0 ≤ d) (hx : ample K d) : lower K ((h+d*(B-A))/B) := by
  obtain ⟨H,g,hg,hmark⟩ := find_marker ha hb hl hj hJ hR cur hu hit
  exact repeated_lower inU hs inK hmark hg hj hJ W hW hslow hB hh hd hx

end Family

end PeakPressure

import PeakPressure.Packing

/-! Packing above one transverse interval. The longer direction is not assumed fixed. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable {L : Family ι} {s n J R U : ℝ} {w : List ι}

theorem piece_scale (hw : L.terminal s n U w) {p q : ℝ × ℝ}
    (hx : |p.1-q.1| ≤ dy (-depth L.A L.B w)) :
    |(L.draw w p).1 - (L.draw w q).1| ≤ dy (-n) := by
  rw [L.horiz]
  refine (mul_le_mul_of_nonneg_left hx (dy_pos _).le).trans ?_
  rw [dy_scale]
  apply dy_mono
  unfold depth
  linarith [hw.1, lower_meter L.A L.B s w]

theorem piece_height (hw : L.terminal s n U w)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    {k : ℕ} (hk : w.length ≤ k) {p q : ℝ × ℝ}
    (hx : |p.1-q.1| ≤ dy (-depth L.A L.B w)) (hy : |p.2-q.2| ≤ R) :
    dy n * |(L.draw w p).2 - (L.draw w q).2| ≤
      dy (up L.A L.B s w) * (R+(k:ℝ)*J) := by
  have hn := mul_le_mul_of_nonneg_left (L.vertical hj hJ w p q) (dy_pos n).le
  rw [← mul_assoc, dy_scale] at hn
  have hh : dy (peak L.A L.B w - total L.A w) * |p.1-q.1| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hx (dy_pos _).le).trans ?_
    rw [dy_scale, depth, add_neg_cancel, dy_zero]
  refine hn.trans (mul_le_mul (dy_mono (by unfold up; linarith [hw.1])) ?_ ?_ (dy_pos _).le)
  · rw [mul_assoc ((w.length:ℝ) * J)]
    exact add_le_add hy ((mul_le_mul_of_nonneg_left hh
      (mul_nonneg (Nat.cast_nonneg _) hj)).trans (by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hj))
  · exact add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) hj) (dy_pos _).le) (abs_nonneg _))

def column (L : Family ι) (K : Set (ℝ × ℝ))
    (w : List ι) (x : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ q ∈ K, p = L.draw w q ∧ |q.1-x| ≤ dy (-depth L.A L.B w)/2

theorem piece_count {K : Set (ℝ × ℝ)} (r : 0 ≤ R)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R)
    (hw : L.terminal s n U w) (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    {k : ℕ} (hk : w.length ≤ k) {P : Finset (ℝ × ℝ)}
    (hp : separated P n) (x : ℝ) (hc : ∀ p ∈ P, L.column K w x p) :
    (P.card : ℝ) ≤ (R+(k:ℝ)*J+1) * dy (up L.A L.B s w) := by
  have h0 := mul_nonneg (dy_pos (up L.A L.B s w)).le
    (add_nonneg r (mul_nonneg (Nat.cast_nonneg k) hj))
  refine (count_column hp h0 ?_).trans ?_
  swap
  · have h1 := dy_mono (up_pos L.A L.B s w)
    rw [dy_zero] at h1
    linarith
  · intro p h q g
    obtain ⟨p',hp',rfl,he⟩ := hc p h
    obtain ⟨q',hq',rfl,he'⟩ := hc q g
    have hm : |p'.1-q'.1| ≤ dy (-depth L.A L.B w) := by
      rw [abs_sub_comm] at he'
      linarith [abs_sub_le p'.1 x q'.1]
    exact ⟨piece_scale hw hm, piece_height hw hj hJ hk hm (hR p' hp' q' hq')⟩

end Family

end PeakPressure

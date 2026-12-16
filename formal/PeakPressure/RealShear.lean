import PeakPressure.Soft

/-! Shear bound at the true contribution scale for each suffix. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family

theorem exact_shear (L : Family ι) {J : ℝ} (hj : 0 ≤ J)
    (hJ : ∀ i, |L.c i| ≤ dy (-L.A i) * J) (w : List ι) (p q : ℝ × ℝ) :
    |(L.draw w p).2 - (L.draw w q).2| ≤ dy (-total L.B w) *
      (|p.2-q.2| + J * tilt L.A L.B w * |p.1-q.1|) := by
  induction w with
  | nil =>
    simp [draw,total,tilt,cuts]
    exact mul_nonneg hj (abs_nonneg _)
  | cons i w ih =>
    rw [draw_cons, draw_cons, letter, letter]
    simp only [add_sub_add_right_eq_sub, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,L.ratioB,L.horiz,tilt_cons]
    have h₀ := mul_le_mul_of_nonneg_right (hJ i)
      (mul_nonneg (dy_pos (-total L.A w)).le (abs_nonneg (p.1-q.1)))
    have ht := mul_le_mul_of_nonneg_left ih (dy_pos (-L.B i)).le
    refine (add_le_add h₀ ht).trans ?_
    rw [total,total]
    have hw : dy (-L.A i) * dy (-total L.A w) =
        dy (-(L.B i + total L.B w)) * dy (L.B i + total L.B w - (L.A i + total L.A w)) := by
      rw [dy_scale,dy_scale]
      congr 1
      ring
    rw [neg_add (L.B i), dy_add] at hw ⊢
    have hm := congrArg (fun z => z * J * |p.1-q.1|) hw
    linarith only [hm]

variable {L : Family ι} {s n J R U : ℝ} {w : List ι}

theorem soft_height (hw : L.terminal s n U w)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.A i) * J) (hr : 0 ≤ R)
    {p q : ℝ × ℝ}
    (hx : |p.1-q.1| ≤ dy (-depth L.A L.B w)) (hy : |p.2-q.2| ≤ R) :
    dy n * |(L.draw w p).2 - (L.draw w q).2| ≤
      dy (up L.A L.B s w) * ((R+J)*loadAt L.A L.B w) := by
  have hn := mul_le_mul_of_nonneg_left (L.exact_shear hj hJ w p q) (dy_pos n).le
  rw [← mul_assoc,dy_scale] at hn
  have h₀ : 0 ≤ tilt L.A L.B w := cuts_nn (fun _ _ => (dy_pos _).le) _
  have h₁ := mul_le_mul_of_nonneg_left (load_one L.A L.B w) hr
  have h₂ := mul_le_mul_of_nonneg_left hx (mul_nonneg hj h₀)
  refine hn.trans (mul_le_mul (dy_mono (by unfold up; linarith [hw.1])) ?_ ?_ (dy_pos _).le)
  · unfold loadAt at *
    linarith
  · positivity

end Family

end PeakPressure

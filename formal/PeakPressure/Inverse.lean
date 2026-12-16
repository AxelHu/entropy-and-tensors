import PeakPressure.Maps

/-! The inverse map in the sup norm uses the same peak clock as the cover. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable (L : Family ι)

theorem onto (w : List ι) : Function.Surjective (L.draw w) := by
  induction w with
  | nil => exact fun p => ⟨p,rfl⟩
  | cons i w ih =>
    intro p
    have ha : L.a i ≠ 0 := abs_pos.mp (by rw [L.ratioA]; exact dy_pos _)
    have hb : L.b i ≠ 0 := abs_pos.mp (by rw [L.ratioB]; exact dy_pos _)
    let x := (p.1-L.u i)/L.a i
    let y := (p.2-L.v i-L.c i*x)/L.b i
    obtain ⟨q,hq⟩ := ih (x,y)
    refine ⟨q, ?_⟩
    rw [draw_cons,hq]
    apply Prod.ext
    · change L.a i*((p.1-L.u i)/L.a i)+L.u i = p.1
      rw [mul_div_cancel₀ _ ha];ring
    · change L.c i*x + L.b i*((p.2-L.v i-L.c i*x)/L.b i)+L.v i = p.2
      rw [mul_div_cancel₀ _ hb];ring

theorem vert_same (w : List ι) (p q : ℝ × ℝ) (hx : p.1 = q.1) :
    |(L.draw w p).2-(L.draw w q).2| = dy (-total L.B w)*|p.2-q.2| := by
  induction w with
  | nil => simp [draw,total]
  | cons i w ih =>
    have he := L.horiz w p q
    rw [hx, sub_self, abs_zero, mul_zero, abs_eq_zero,sub_eq_zero] at he
    rw [draw_cons,draw_cons,letter,letter]
    simp only [add_sub_add_right_eq_sub, he, add_sub_add_left_eq_sub,
      ← mul_sub,abs_mul, L.ratioB,ih,total,neg_add,dy_add,mul_assoc]

theorem horiz_back (w : List ι) (p q : ℝ × ℝ) :
    |p.1-q.1| = dy (total L.A w)*|(L.draw w p).1-(L.draw w q).1| := by
  rw [L.horiz,← mul_assoc,dy_scale,add_neg_cancel,dy_zero,one_mul]

theorem vert_back {J : ℝ} (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (w : List ι) (p q : ℝ × ℝ) :
    |p.2-q.2| ≤ dy (total L.B w)*|(L.draw w p).2-(L.draw w q).2| +
      (w.length:ℝ) * J * dy (peak L.A L.B w) * |(L.draw w p).1-(L.draw w q).1| := by
  let r := (q.1,p.2)
  have h₁ : dy (-total L.B w) * |p.2-q.2| ≤
      |(L.draw w p).2-(L.draw w q).2| + |(L.draw w p).2-(L.draw w r).2| := by
    rw [← show |(L.draw w r).2-(L.draw w q).2| = dy (-total L.B w)*|p.2-q.2| from
      L.vert_same w r q rfl, add_comm, abs_sub_comm (L.draw w p).2 (L.draw w r).2]
    exact abs_sub_le _ _ _
  have h₂ := h₁.trans (add_le_add_right (L.vertical hj hJ w p r) _)
  change _ ≤ _ + dy (-total L.B w)*(|p.2-p.2| +
    (w.length:ℝ)*J*dy (peak L.A L.B w - total L.A w)*|p.1-q.1|) at h₂
  rw [sub_self,abs_zero,zero_add,L.horiz_back w p q] at h₂
  refine (mul_le_mul_iff_right₀ (dy_pos (-total L.B w))).mp (h₂.trans ?_)
  rw [mul_add (dy (-total L.B w)),← mul_assoc (dy (-total L.B w)) (dy (total L.B w)),dy_scale,neg_add_cancel,
    dy_zero,one_mul,mul_assoc ((w.length:ℝ) * J) (dy (peak L.A L.B w - total L.A w)),
    ← mul_assoc (dy (peak L.A L.B w - total L.A w))]
  rw [dy_scale,sub_add_cancel]
  exact le_of_eq (by ring)

theorem raised {J : ℝ} (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (w : List ι) {p q : ℝ × ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : dist (L.draw w p) (L.draw w q) ≤ t) :
    dist p q ≤ dy (peak L.A L.B w) * ((w.length:ℝ)*J+1)*t := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hc
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  have hpos := dy_pos (peak L.A L.B w)
  have hlen := mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.length) hj
  have hx := (L.horiz_back w p q).le.trans
    (mul_le_mul (dy_mono (left_le L.A L.B w)) hc.1 (abs_nonneg _) hpos.le)
  have hy := (L.vert_back hj hJ w p q).trans (add_le_add
    (mul_le_mul (dy_mono (right_le L.A L.B w)) hc.2 (abs_nonneg _) hpos.le)
    (mul_le_mul_of_nonneg_left hc.1 (mul_nonneg hlen hpos.le)))
  exact ⟨hx.trans (by nlinarith [mul_nonneg hlen (mul_nonneg hpos.le ht)]),
    hy.trans (le_of_eq (by ring))⟩

end Family

end PeakPressure

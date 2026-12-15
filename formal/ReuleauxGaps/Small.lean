import ReuleauxGaps.Chord

/-! Uniform lower barrier for the normalized ratio of two chords. -/
noncomputable section
open Set Real
namespace ReuleauxGaps
set_option maxHeartbeats 1000000

lemma ratio_poly {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    1 ≤ (1-0.76*u)*(1+0.98*(u+u^2))*(1+0.45*u) := by
  have h2 : u^2 ≤ u := by nlinarith
  have h3 : u^3 ≤ u^2 := by nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg u)]
  have h4 : u^4 ≤ u^3 := by nlinarith [mul_le_mul_of_nonneg_right h3 hu]
  linarith

lemma ratio_cube {u a b : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (ha : 0 < a) (hb : 0 ≤ b)
    (h : (1+0.98*(u+u^2))*a^2 ≤ b^2) :
    a^3 ≤ (1-0.76*u)*b^3 := by
  have hc : (1+0.45*u)*a ≤ b := by
    have hh : (1+0.45*u)^2 ≤ 1+0.98*(u+u^2) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hh (sq_nonneg a)
    nlinarith [mul_pow (1+0.45*u) a 2, show 0 ≤ (1+0.45*u)*a from by positivity]
  have hp : 0 ≤ 1-0.76*u := by linarith
  calc
    _ ≤ ((1-0.76*u)*(1+0.98*(u+u^2))*(1+0.45*u))*a^3 :=
         le_mul_of_one_le_left (by positivity) (ratio_poly hu hv)
    _ = (1-0.76*u)*((1+0.98*(u+u^2))*a^2)*((1+0.45*u)*a) := by ring
    _ ≤ (1-0.76*u)*b^2*b := by gcongr
    _ = _ := by ring

lemma ratio_distance {s t : ℝ} (hs : 0 < s) (hb : s ≤ 0.002)
    (ht : 0 < t) (he : t ≤ 0.002) :
    (1+0.98*(min s t/t+(min s t/t)^2))*d t ^ 2 ≤ d t ^ 2 + r t*d s*d (s+t) := by
  have hr : 0.998 ≤ r t := by linarith [r_lower ht.le]
  have h0 := d_pos ht (by linarith [L_bounds.1] : t ≤ 2*L)
  have h1 := d_le ht.le
  have h2 := d_small hs (by linarith : s ≤ 0.01)
  have h3 := d_small (add_pos hs ht) (by linarith : s+t ≤ 0.01)
  have h4 : 0 < min s t := lt_min hs ht
  have h5 : 0.999*min s t ≤ d s := by linarith [min_le_left s t]
  have h6 : 0.999*(min s t+t) ≤ d (s+t) := by linarith [min_le_left s t]
  have h7 : 0 < r t := by linarith
  have h8 : 0 < d s := by linarith
  rw [add_mul,one_mul]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ 0.98*(min s t/t+(min s t/t)^2)*t^2 := by gcongr
    _ = 0.98*min s t*(min s t+t) := by field_simp;ring
    _ ≤ 0.998*(0.999*min s t)*(0.999*(min s t+t)) := by nlinarith [mul_pos h4 ht]
    _ ≤ _ := by gcongr

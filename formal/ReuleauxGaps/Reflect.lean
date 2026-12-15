import ReuleauxGaps.Chord

/-! Uniform control on the term reflected across the middle of an arc. -/
noncomputable section
open Set Real
namespace ReuleauxGaps
set_option maxHeartbeats 1000000

variable {s t : ℝ}

lemma reflected (hs : 0 < s) (hb : s ≤ 0.002) (ht : t ∈ Ioo 0 L) :
    K (L-s) t - K L t ≤ 0.31*s := by
  obtain ⟨hr,hu⟩ := r_bounds ht
  have he := (abs_le.mp (abs_cos_sub_cos_le (L-s+t/2) (L+t/2))).2
  rw [show L-s+t/2-(L+t/2) = -s by ring,abs_neg,abs_of_pos hs] at he
  have h : 1-2*r t*s ≤ d t ^ 2 + r t*d (L-s)*d (L-s+t) := by
    rw [D_L_sq];nlinarith
  have he2 : 1-2*r t*s ≤ D (L-s) t ^ 2 := by
    rw [D,sq_sqrt (by nlinarith)];assumption
  have hD := sqrt_nonneg (d t ^ 2 + r t*d (L-s)*d (L-s+t))
  change 0 ≤ D (L-s) t at hD
  have h3 : 1-3*r t*s ≤ D (L-s) t ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (D (L-s) t -1)) (show 0 ≤ D (L-s) t + 1/2 by linarith)]
  have hp : 0.99 ≤ D (L-s) t ^ 3 := by nlinarith
  have hc : r t * (1-r t^2)^2 ≤ 0.4 := by
    have hlo : 0 ≤ 1-r t^2 := by nlinarith
    have hbase : r t * (1-r t^2) ≤ 0.4 := by
      nlinarith [mul_nonneg (sq_nonneg (r t - 0.6)) (show 0 ≤ r t + 1.2 by linarith)]
    calc
      _ ≤ r t*(1-r t^2) := by
        rw [sq (1-r t^2),← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (by nlinarith)
      _ ≤ _ := hbase
  rw [K,K,D_L,K_num,one_pow,div_one,sub_le_iff_le_add,
    div_le_iff₀ (show 0 < D (L-s) t ^ 3 by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (1-r t^2)),
    mul_le_mul_of_nonneg_right hc hs.le]

lemma D_sq (hs : 0 < s) (hb : s ≤ L) (ht : t ∈ Ioo 0 L) :
    D s t ^ 2 = d t ^ 2 + r t*d s*d (s+t) := by
  have h := (r_bounds ht).1
  have h1 := d_pos hs (by linarith : s ≤ 2*L)
  have h2 := d_pos (add_pos hs ht.1) (by linarith [ht.2] : s+t ≤ 2*L)
  exact Real.sq_sqrt (by positivity)

lemma D_start (hs : 0 < s) (hb : s ≤ L) (ht : t ∈ Ioo 0 L) : d t ≤ D s t := by
  have h := (r_bounds ht).1
  have h1 := d_pos hs (by linarith : s ≤ 2*L)
  have h2 := d_pos (add_pos hs ht.1) (by linarith [ht.2] : s+t ≤ 2*L)
  exact (le_sqrt (d_pos ht.1 (by linarith [ht.2,ht.1])).le (by positivity)).mpr
    (le_add_of_nonneg_right (by positivity))

lemma K_start (hs : 0 < s) (hb : s ≤ L) (ht : t ∈ Ioo 0 L) :
    K s t ≤ K 0 t := by
  rw [K,K,D_zero ht]
  have hp := d_pos ht.1 (by linarith [ht.1,ht.2] : t ≤ 2*L)
  have h := D_start hs hb ht
  gcongr

lemma W_lower (hs : 0 < s) (hb : s ≤ 0.002) (ht : t ∈ Ioo 0 L) :
    (K 0 t - K s t)/2 - 0.31*s ≤ W s t := by
  have h : L-t ∈ Ioo 0 L := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h1 := reflected hs hb ht
  have h2 := reflected hs hb h
  have h3 := K_start hs (by linarith [L_bounds.1]) h
  unfold W B
  rw [sub_zero]
  linarith

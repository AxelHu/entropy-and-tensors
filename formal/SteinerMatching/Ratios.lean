import SteinerMatching.Table

/-! The second pair estimate summed across a three-point cut. -/
noncomputable section
open Finset
namespace SteinerMatching
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

lemma cross_cauchy (s : Finset ι) (p q a : ι → ι → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j) (ha : ∀ i j, a i j ^ 2 ≤ p i j * q i j) :
    (cross s a)^2 ≤ cross s p * cross s q := by
  have h := cauchy (s ×ˢ sᶜ) (fun x => p x.1 x.2) (fun x => q x.1 x.2)
    (fun x => a x.1 x.2) (fun x _ => hp _ _) (fun x _ => hq _ _) (fun x _ => ha _ _)
  simpa only [sum_product,cross] using h

omit [Fintype ι] [DecidableEq ι] in
lemma lower_fee {m s h u : ℝ} (hs : 0 < s) (hu : u ≤ tri m*h) :
    -12*fee m h s+14*fee m h s^2/s ≤ -12*u+14*u^2/s := by
  unfold fee
  rcases le_total (tri m*h) (3*s/7) with hx|hx
  · rw [min_eq_left hx]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 6*s - 7*(tri m*h+u) by linarith)]
  · rw [min_eq_right hx]
    field_simp
    nlinarith only [sq_nonneg (7*u-3*s)]

namespace Table
variable (a : Table ι)

def corr (i j : ι) := (a.δ i j)^2/Real.sqrt (a.r i*a.r j)

lemma corr_total (s : Finset ι) {b : ℝ} (hb : 0 < b)
    (hs : (s.card:ℝ)*sᶜ.card ≤ b^2) :
    2*(cross s a.δ)^2/b ≤ cross s a.corr := by
  let p := fun i j => Real.sqrt (a.r i*a.r j)
  have hpos i j : 0 < p i j := Real.sqrt_pos.mpr (mul_pos (a.pos _) (a.pos _))
  have hp i j : 0 ≤ a.corr i j := div_nonneg (sq_nonneg _) (hpos i j).le
  have hw := cross_cauchy s (fun _ _ => 1) (fun i j => a.r i*a.r j) p
    (fun _ _ => by norm_num) (fun _ _ => (mul_pos (a.pos _) (a.pos _)).le)
    (fun i j => by rw [one_mul]; exact (Real.sq_sqrt (mul_pos (a.pos _) (a.pos _)).le).le)
  rw [cross_const,mul_one] at hw
  have hm := cross_prod s (p:=a.r)
  rw [a.norm] at hm
  have hr : cross s p ≤ b/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hw,mul_le_mul_of_nonneg_left hm
      (show 0 ≤ (s.card:ℝ)*sᶜ.card by positivity),hs]
  have ht := cross_cauchy s p a.corr a.δ (fun i j => (hpos i j).le) hp
    (fun i j => by change _ ≤ p i j*(_/p i j); rw [mul_div_cancel₀ _ (hpos i j).ne'])
  have hx : 0 ≤ cross s a.corr := sum_nonneg fun i _ => sum_nonneg fun j _ => hp i j
  apply (div_le_iff₀ hb).2
  linarith only [ht,mul_le_mul_of_nonneg_right hr hx]

lemma cross_extra (s : Finset ι) :
    cross s (fun i j => a.δ i j*extra (a.r i) (a.r j)) ≤ a.Z*(a.W-k^2) := by
  have h := cross_le_total s (f:=fun i j => extra (a.r i) (a.r j))
    (fun _ _ => by unfold extra; ring) (fun _ _ => extra_pos (a.pos _) (a.pos _))
  rw [extra_sum a.norm] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h a.Z_nonneg)
  unfold cross
  simp only [mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (price_le a.nonneg _ _) (extra_pos (a.pos _) (a.pos _))

lemma cross_second (s : Finset ι) (hs : 0 < a.z s) :
    8*cross s a.x - 4*cross s (fun i j => a.δ i j*extra (a.r i) (a.r j))
      -12*cross s a.δ+7*cross s a.corr ≤ cross s a.g := by
  unfold cross
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have h := (a.edge i j).second_bound (hs.trans_le (price_ge a.nonneg hi hj))
  unfold g corr δ
  rw [← mul_div_assoc]
  linarith only [h]

lemma triple_ratios (s : Finset ι) (hs : 0 < a.z s) (ht : s.card = 3)
    (h b : ℝ) (hz : a.Z ≤ h) (hb : 0 < b) (hj : tri k ≤ b^2) :
    8*cross s a.x -4*a.Z*(a.W-k^2)-12*fee k h b + 14*fee k h b^2/b ≤ cross s a.g := by
  have he : (s.card:ℝ)*sᶜ.card = tri k := by
    have hc := side_sum s
    rw [ht,Nat.cast_ofNat] at hc ⊢
    unfold tri
    linarith
  have hu : cross s a.δ ≤ tri k*h := by
    rw [← he,← cross_const]
    exact cross_mono fun _ _ _ _ => (price_le a.nonneg _ _).trans hz
  have hq := a.corr_total s hb (he.le.trans hj)
  rw [show 2*(cross s a.δ)^2/b=2*((cross s a.δ)^2/b) by ring] at hq
  have hf := lower_fee hb hu
  simp only [mul_div_assoc] at hf ⊢
  linarith only [a.cross_second s hs,a.cross_extra s,hq,hf]

end Table
end SteinerMatching

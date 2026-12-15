import SteinerMatching.Scalar

/-! The charge of an individual pair in a priced cut. -/
noncomputable section
namespace SteinerMatching
set_option maxHeartbeats 1300000

def low (r s x : ℝ) := x^2-(r-s)^2
def high (r s x : ℝ) := (r+s)^2-x^2
def credit (r s x t : ℝ) := r⁻¹*s⁻¹*(low r s x*high r s x)/t
def extra (r s : ℝ) := r⁻¹*s+s⁻¹*r-2
def loss (r s x : ℝ) := r⁻¹*s⁻¹*high r s x

structure Edge (r s x t : ℝ) : Prop where
  left : 0 < r
  right : 0 < s
  price : 0 ≤ t
  bottom : |r-s|+t ≤ x
  top : x ≤ r+s-t

namespace Edge
variable {r s x t : ℝ} (a : Edge r s x t)
include a

lemma swap : Edge s r x t :=
  ⟨a.right, a.left, a.price, by rw [abs_sub_comm]; exact a.bottom, by linarith [a.top]⟩

lemma le_dist : t ≤ x := by linarith [a.bottom, abs_nonneg (r-s)]
lemma le_left : t ≤ r := by linarith [a.bottom, a.top, neg_le_abs (r-s)]
lemma le_right : t ≤ s := a.swap.le_left

lemma low_bound : t*(2*x-t) ≤ low r s x := by
  have h := a.bottom
  rw [← le_sub_iff_add_le] at h
  unfold low
  nlinarith [sq_le_sq.mpr (h.trans (le_abs_self _))]

lemma high_bound : t*(2*x+t) ≤ high r s x := by
  unfold high
  nlinarith [a.top, a.left,a.right,a.le_dist,a.price]

lemma low_nonneg : 0 ≤ low r s x :=
  le_trans (mul_nonneg a.price (by linarith [a.le_dist,a.price])) a.low_bound

lemma high_nonneg : 0 ≤ high r s x :=
  le_trans (mul_nonneg a.price (by linarith [a.le_dist,a.price])) a.high_bound

lemma loss_strong :
    2*t*(r⁻¹+s⁻¹)-t^2*r⁻¹*s⁻¹ ≤ loss r s x := by
  have hr := a.left
  have hs := a.right
  unfold loss high
  field_simp
  nlinarith [a.top,a.le_dist,a.price]

lemma loss_simple : 3/2*t*(r⁻¹+s⁻¹) ≤ loss r s x := by
  have hr := a.left
  have hs := a.right
  refine le_trans ?_ a.loss_strong
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left a.le_left a.price,
    mul_le_mul_of_nonneg_left a.le_right a.price]

lemma first_bound (ht : 0 < t) : 4*x-t^2/x ≤ credit r s x t := by
  have hx : 0 < x := ht.trans_le a.le_dist
  have hr := a.left
  have hs := a.right
  let p := low r s x
  let h := high r s x
  let p' := t*(2*x-t)
  let h' := t*(2*x+t)
  have hp : 0 ≤ p' := mul_nonneg ht.le (by linarith [a.le_dist])
  have hh : 0 ≤ h' := mul_nonneg ht.le (by linarith)
  have hmul : p'*h'*(p+h) ≤ p*h*(p'+h') := by
    linarith only [mul_nonneg (mul_nonneg (show 0 ≤ p from a.low_nonneg) hp)
      (show 0 ≤ h-h' from sub_nonneg.mpr a.high_bound),
      mul_nonneg (mul_nonneg (show 0 ≤ h from a.high_nonneg) hh)
      (show 0 ≤ p-p' from sub_nonneg.mpr a.low_bound)]
  rw [show p+h=4*r*s by unfold p h low high; ring] at hmul
  unfold credit
  field_simp
  unfold p' h' p h at hmul
  apply le_of_mul_le_mul_left _ (show 0 < 4*t by positivity)
  linarith only [hmul]

lemma coarse (ht : 0 < t) : 3*x ≤ credit r s x t := by
  have hx := ht.trans_le a.le_dist
  have hh : t^2/x ≤ x := (div_le_iff₀ hx).mpr (by nlinarith [a.le_dist])
  linarith only [hh, a.first_bound ht]

private lemma finer (ht : 0 < t) (hsr : s ≤ r) :
    8*x-4*t*(extra r s+3)+7*t^2/Real.sqrt (r*s) ≤ credit r s x t := by
  have hr := a.left
  have hs := a.right
  have hx := ht.trans_le a.le_dist
  let b := s^2-(x-r)^2
  let v := t*(2*s-t)
  have hv : v ≤ b := by
    unfold v b
    nlinarith [sq_le_sq' (show -(s-t) ≤ x-r by linarith [a.bottom, le_abs_self (r-s)])
      (show x-r ≤ s-t by linarith [a.top])]
  have hb : b ≤ 2*r*x := by unfold b; nlinarith [sq_nonneg x]
  have hh : v*(4*r*x-v) ≤ low r s x*high r s x := by
    rw [show low r s x*high r s x = b*(4*r*x-b) by unfold low high b; ring]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 4*r*x-v-b by linarith)]
  have ht' : 7*Real.sqrt (r*s) ≤ 4*(r+s)-t := by
    have hr' : 2*Real.sqrt (r*s) ≤ r+s :=
      le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (r-s)])
        (by positivity)
    have ht' : t ≤ Real.sqrt (r*s) :=
      Real.le_sqrt_of_sq_le (by nlinarith [a.le_right,a.le_left])
    linarith
  have hu : 7*t^2/Real.sqrt (r*s) = 7*t^2*Real.sqrt (r*s)/(r*s) := by
    have ht0 : 0 < Real.sqrt (r*s) := Real.sqrt_pos.2 (by positivity)
    apply (div_eq_div_iff ht0.ne' (by positivity)).2
    rw [mul_assoc (7*t^2), ← pow_two, Real.sq_sqrt (by positivity)]
  rw [hu]
  unfold credit extra
  field_simp
  unfold v at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht' (show 0 ≤ t^3 by positivity),
    mul_le_mul_of_nonneg_left a.top (show 0 ≤ 4*t^2*r by positivity)]

lemma second_bound (ht : 0 < t) :
    8*x-4*t*(extra r s+3)+7*t^2/Real.sqrt (r*s) ≤ credit r s x t := by
  rcases le_total s r with h|h
  · exact a.finer ht h
  · rw [show extra r s = extra s r by unfold extra; ring, mul_comm r s,
      show credit r s x t = credit s r x t by unfold credit low high; ring]
    exact a.swap.finer ht h

end Edge
end SteinerMatching

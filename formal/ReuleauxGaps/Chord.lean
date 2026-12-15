import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A chord and the cross-arc Green kernel. -/
noncomputable section
open Set Real
namespace ReuleauxGaps
set_option maxHeartbeats 1000000

def L := π/3
def d (x : ℝ) := 2*sin (x/2)
def r (t : ℝ) := d (L-t)
def D (s t : ℝ) := √(d t ^ 2 + r t * d s * d (s+t))
def K (s t : ℝ) := d t ^ 2 * sin (L-t/2) ^ 2 / D s t ^ 3
def B (s t : ℝ) := (K s t + K (L-s) t + K s (L-t) + K (L-s) (L-t))/2
def W (s t : ℝ) := B 0 t - B s t

theorem L_bounds : 1 < L ∧ L < 1.05 := by
  unfold L
  constructor <;> linarith [pi_gt_three,pi_lt_d2]

lemma d_mul (x y : ℝ) : d x * d y = 2 * (cos ((x-y)/2) - cos ((x+y)/2)) := by
  rw [cos_sub_cos]
  rw [show ((x-y)/2+(x+y)/2)/2 = x/2 by ring,
      show ((x-y)/2-(x+y)/2)/2 = -(y/2) by ring,sin_neg]
  unfold d;ring

lemma d_sq (x : ℝ) : d x ^ 2 = 2 * (1 - cos x) := by
  rw [sq,d_mul]
  simp [show (x+x)/2=x by ring]

@[simp] lemma d_L : d L = 1 := by
  rw [d,L,show π/3/2=π/6 by ring,sin_pi_div_six];norm_num

lemma d_pos {x : ℝ} (hx : 0 < x) (ht : x ≤ 2*L) : 0 < d x := by
  unfold L at ht
  exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

lemma d_le {x : ℝ} (hx : 0 ≤ x) : d x ≤ x := by
  unfold d;linarith [sin_le (show 0 ≤ x/2 by linarith)]

lemma d_short {x : ℝ} (hx : 0 < x) (ht : x ≤ 0.6) :
    0.97 * x ≤ d x := by
  have h := sin_gt_sub_cube (x:=x/2) (by linarith) (by linarith)
  have hx2 : x^2 ≤ 0.6^2 := by gcongr
  unfold d;nlinarith [mul_le_mul_of_nonneg_right hx2 hx.le]

lemma d_small {x : ℝ} (hx : 0 < x) (ht : x ≤ 0.01) :
    0.999 * x ≤ d x := by
  have h := sin_gt_sub_cube (x:=x/2) (by linarith) (by linarith)
  have hx2 : x^2 ≤ 0.01^2 := by gcongr
  unfold d;nlinarith [mul_le_mul_of_nonneg_right hx2 hx.le]

lemma r_bounds {t : ℝ} (h : t ∈ Ioo 0 L) : 0 < r t ∧ r t ≤ 1 := by
  rcases h with ⟨a,b⟩
  refine ⟨d_pos (by linarith) (by linarith),?_⟩
  conv_rhs => rw [← d_L]
  unfold r d L
  unfold L at b
  gcongr
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

lemma r_lower {t : ℝ} (h : 0 ≤ t) : 1-t ≤ r t := by
  have he := Real.abs_sin_sub_sin_le (L/2) ((L-t)/2)
  rw [show L/2 - (L-t)/2 = t/2 by ring,abs_of_nonneg (by linarith : 0 ≤ t/2)] at he
  have hl := d_L
  unfold r d
  unfold d at hl
  linarith [(abs_le.mp he).2]

lemma D_L_sq (s t : ℝ) :
    d t ^ 2 + r t * d (L-s) * d (L-s+t) =
     1 - 2*r t*(cos (L-s+t/2) - cos (L+t/2)) := by
  have h : d t ^ 2 + r t * d (L+t) = 1 := by
    rw [r,d_sq,d_mul,show (L-t-(L+t))/2 = -t by ring,cos_neg,
      show (L-t+(L+t))/2=L by ring,L,cos_pi_div_three];ring
  rw [mul_assoc,d_mul,show (L-s-(L-s+t))/2 = -(t/2) by ring,cos_neg,
    show (L-s+(L-s+t))/2 = L-s+t/2 by ring]
  have h1 := d_mul L (L+t)
  rw [d_L,one_mul,show (L-(L+t))/2 = -(t/2) by ring,cos_neg,
    show (L+(L+t))/2 = L+t/2 by ring] at h1
  rw [h1] at h
  linarith

lemma K_num (t : ℝ) : d t ^ 2 * sin (L-t/2) ^ 2 = (1-r t^2)^2/4 := by
  have e : 1-r t^2 = 2*d t*sin (L-t/2) := by
    rw [r,d_sq]
    have a := d_mul t (2*L-t)
    rw [show (t-(2*L-t))/2= -(L-t) by ring,cos_neg,
        show (t+(2*L-t))/2=L by ring,
        show d (2*L-t) = 2*sin (L-t/2) by rw [d];congr 2;ring] at a
    have b : cos L=1/2 := cos_pi_div_three
    linarith
  rw [e];ring

@[simp] lemma D_L (t : ℝ) : D L t = 1 := by
  have he := D_L_sq 0 t
  rw [sub_zero] at he
  rw [D,he];simp

lemma D_zero {t : ℝ} (h : t ∈ Ioo 0 L) : D 0 t = d t := by
  have hd := d_pos h.1 (by linarith [h.1,h.2] : t ≤ 2*L)
  rw [D,show d 0=0 by simp [d]]
  simpa using sqrt_sq hd.le

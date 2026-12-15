import PolygonStar.Charges
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Real PlanarStar
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 1200000

def phase (n : ℕ) : ℝ := π/(2*n)
def sharp (n : ℕ) : ℝ := 2/(n*tan (phase n))
def gap (n : ℕ) : ℝ := C-sharp n

lemma scale {n : ℕ} (hn : 0 < n) : (n:ℝ)*phase n=π/2 := by
  unfold phase; field_simp

lemma phase_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 < phase n ∧ phase n < π/4 := by
  have hp : 0 < n := by omega
  have hj : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < phase n := by unfold phase; positivity
  exact ⟨hl,by nlinarith [scale hp]⟩

lemma sharp_pos {n : ℕ} (hn : 3 ≤ n) : 0 < sharp n := by
  obtain ⟨h,h'⟩ := phase_bounds hn
  have ht := tan_pos_of_pos_of_lt_pi_div_two h (by linarith)
  have hp : 0 < n := by omega
  unfold sharp; positivity

lemma sharp_cot {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*sharp n = 2*cot (π/(2*n)) := by
  unfold sharp phase
  rw [cot_eq_cos_div_sin,tan_eq_sin_div_cos,← mul_div_assoc]
  rw [mul_div_mul_left _ _ (show (n:ℝ) ≠ 0 by positivity),div_div_eq_mul_div,mul_div_assoc]

lemma gap_nn {n : ℕ} (hn : 3 ≤ n) : 0 ≤ gap n := by
  have hp : 0 < n := by omega
  obtain ⟨h,h'⟩ := phase_bounds hn
  have ht := le_tan h.le (by linarith)
  have ht' := lt_of_lt_of_le h ht
  unfold gap sharp C
  rw [sub_nonneg,div_le_div_iff₀ (by positivity) pi_pos]
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n),scale hp]

private lemma tangent_remainder {a : ℝ} (ha : 0 ≤ a) : sin a - a*cos a ≤ a^3/3 := by
  let f := fun x : ℝ => x^3/3 - sin x + x*cos x
  have hd (x : ℝ) : HasDerivAt f (x*(x-sin x)) x := by
    have h := hasDerivAt_id' x
    convert ((((h.pow 3).div_const 3).sub h.sin).add (h.mul h.cos)) using 1
    norm_num;ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    (fun x => by
      rw [(hd x).deriv]
      rcases le_total 0 x with h|h
      · exact mul_nonneg h (sub_nonneg.mpr (sin_le h))
      · have hs := sin_le (neg_nonneg.mpr h)
        rw [sin_neg] at hs
        exact mul_nonneg_of_nonpos_of_nonpos h (by linarith))
  have hh := hm ha
  simp [f] at hh
  linarith

theorem gap_budget {n : ℕ} (hn : 4 ≤ n) : (n:ℝ)*gap n < 11/40 := by
  have hp : 0 < n := by omega
  have hc : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := scale hp
  obtain ⟨ha,hb⟩ := phase_bounds (n:=n) (by omega)
  have hl : phase n < 11/28 := by nlinarith [pi_lt_d4]
  have ht := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have he : (n:ℝ)*C*phase n = 2 := by unfold C;field_simp;linarith
  have hr : (24/25)*phase n < sin (phase n) := by
    have hx : phase n ^2 < 4/25 := by nlinarith
    exact lt_trans (by nlinarith [mul_lt_mul_of_pos_right hx ha])
      (sin_gt_sub_cube ha (by linarith))
  unfold gap
  rw [mul_sub,sharp_cot hp,cot_eq_cos_div_sin]
  change n*C - 2*(cos (phase n)/sin (phase n)) < 11/40
  apply lt_of_mul_lt_mul_right _ ha.le
  rw [sub_mul,he]
  field_simp
  nlinarith [tangent_remainder ha.le, mul_lt_mul_of_pos_left hr ha,
    mul_lt_mul_of_pos_right hl (pow_pos ha 2)]

lemma sharp_large {n : ℕ} (hn : 4 ≤ n) : 1 < sharp n := by
  have hc : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := gap_budget hn
  unfold gap at h
  nlinarith [C_bounds.1]
end PolygonStar

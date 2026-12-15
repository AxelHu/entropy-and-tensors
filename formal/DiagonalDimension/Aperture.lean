import DiagonalDimension.Magnitude

/-! One rectangular frequency count for both small-ball and coding estimates. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

def width (V s : ℝ) : ℕ := ⌊Real.sqrt V / |s|⌋₊ + 1
def aperture (V s : ℝ) := (width V s:ℝ) * |s|

lemma width_pos (V s : ℝ) : 0 < width V s := Nat.succ_pos _

lemma aperture_pos (V : ℝ) {s : ℝ} (hs : s ≠ 0) : 0 < aperture V s :=
  mul_pos (Nat.cast_pos.mpr (width_pos V s)) (abs_pos.mpr hs)

lemma aperture_le {V s : ℝ} : |s| ≤ aperture V s :=
  le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr (width_pos _ _))

lemma aperture_gt (V : ℝ) {s : ℝ} (hs : s ≠ 0) : Real.sqrt V < aperture V s := by
  rw [aperture,←div_lt_iff₀ (abs_pos.mpr hs),width]
  push_cast
  exact Nat.lt_floor_add_one _

lemma aperture_hi {V s : ℝ} (hs : s ≠ 0) (hw : 1 < width V s) :
    aperture V s ≤ 2 * Real.sqrt V := by
  have hp := abs_pos.mpr hs
  have hf : (1:ℝ) ≤ ⌊Real.sqrt V / |s|⌋₊ := by
    rw [Nat.one_le_cast]
    unfold width at hw
    omega
  have hm := Nat.floor_le (show 0 ≤ Real.sqrt V / |s| by positivity)
  rw [aperture,width,←le_div_iff₀ hp]
  push_cast
  rw [mul_div_assoc]
  linarith

lemma width_log {V c s : ℝ} (hs : s ≠ 0) (hc : 0 < c) (hv : c ≤ V) :
    Real.log (Real.sqrt c) - Real.log |s| ≤ Real.log (width V s) := by
  have hh := (Real.sqrt_le_sqrt hv).trans (aperture_gt _ hs).le
  rw [←Real.log_div (by positivity) (abs_pos.mpr hs).ne']
  exact Real.log_le_log (by positivity) ((div_le_iff₀ (abs_pos.mpr hs)).mpr hh)

def axisV (μ : Law Ω) (X : Ω → I → ℝ) (i : I) := spread μ (fun x => X x i)

omit [Fintype I] in
lemma axisV_nn (μ : Law Ω) (X : Ω → I → ℝ) (i : I) : 0 ≤ axisV μ X i :=
  spread_nn _ _

omit [Fintype I] in
lemma axisV_scale (μ : Law Ω) (X : Ω → I → ℝ) (s : I → ℝ) (i : I) :
    axisV μ (fun x => X x / s) i = axisV μ X i / (s i)^2 := by
  simp only [axisV,spread,Pi.div_apply,←sub_div,div_pow,mean_div]

omit [Fintype I] in
lemma axisCap (μ : Law Ω) (X : Ω → I → ℝ) (s : I → ℝ) (i : I) (hs : s i ≠ 0)
    {R : ℝ} (hr : 0 ≤ R) {V : ℝ} (hv : 0 ≤ V) (hc : axisV μ X i ≤ R*V) :
    μ.H (fun x => grid s (X x) i) ≤ Real.log (width V (s i)) + penalty R := by
  refine price_spread μ (fun x => (X x / s) i) (width_pos _ _) ?_
  change axisV μ (fun x => X x / s) i ≤ _
  rw [axisV_scale,div_le_iff₀ (sq_pos_of_ne_zero hs),mul_assoc,←sq_abs (s i),←mul_pow]
  exact hc.trans (mul_le_mul_of_nonneg_left
    ((Real.sq_sqrt hv).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (aperture_gt V hs).le 2)) hr)

end DiagonalDimension

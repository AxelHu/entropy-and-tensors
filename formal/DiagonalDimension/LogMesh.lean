import DiagonalDimension.Squares
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Square logarithmic depths approximate all radii, allowing a fixed dilation. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

lemma mesh_ratio (c p : ℝ) :
    Tendsto (fun t : ℝ => c * (((⌊t⌋₊:ℝ) + p)/t)^2) atTop (𝓝 c) := by
  have h : Tendsto (fun t : ℝ => p/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [add_div,add_zero,one_pow,mul_one] using
    (((tendsto_nat_floor_div_atTop.add h).pow 2).const_mul c)

lemma mesh_rates {u a b v d : ℝ} (hu : u < a) (hv : b < v) (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, u * (t^2*d) < (⌊t⌋₊:ℝ)^2 * (a*d) ∧
      ((⌊t⌋₊:ℝ)+2)^2 * (b*d) < v * (t^2*d) := by
  filter_upwards [(mesh_ratio a 0).eventually_const_lt hu,
    (mesh_ratio b 2).eventually_lt_const hv,eventually_gt_atTop (0:ℝ)] with t ha hb ht
  rw [add_zero,div_pow,←mul_div_assoc,lt_div_iff₀ (by positivity)] at ha
  rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity)] at hb
  constructor <;> linarith only [mul_lt_mul_of_pos_right ha hd,mul_lt_mul_of_pos_right hb hd]

lemma mesh_scales {K d : ℝ} (hK : 0 < K) (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop,
      K * Real.exp (-(((⌊t⌋₊:ℝ) + 2)^2 * d)) ≤ Real.exp (-(t^2*d)) ∧
      Real.exp (-(t^2*d)) ≤ Real.exp (-((⌊t⌋₊:ℝ)^2 * d)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (Real.log K / d)] with t ht he
  constructor
  · rw [←Real.exp_log hK,←Real.exp_add,Real.exp_le_exp]
    have h : t^2+t ≤ ((⌊t⌋₊:ℝ)+2)^2 := by
      nlinarith [Nat.lt_floor_add_one t]
    linarith only [mul_le_mul_of_nonneg_right h hd.le,(div_le_iff₀ hd).mp he]
  · exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le ht.le) _) hd.le))

def logMesh (d r : ℝ) := Real.sqrt (-Real.log r / d)

lemma log_mesh {d : ℝ} (hd : 0 < d) : Tendsto (logMesh d) (𝓝[>] 0) atTop := by
  simpa only [logMesh,div_eq_mul_inv,Function.comp_def] using
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_mul_const (inv_pos.mpr hd))

lemma log_depth {r d : ℝ} (hd : 0 < d) (hr : 0 < r) (hu : r < 1) :
    logMesh d r ^ 2 * d = -Real.log r := by
  unfold logMesh
  rw [Real.sq_sqrt (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.le hu.le)) hd.le),
    div_mul_cancel₀ _ hd.ne']

end DiagonalDimension

import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A cone of polynomials with nonnegative coefficients and a uniform
approximation to 1 − √(1 − t), including both endpoints. -/
noncomputable section
namespace StarRatio
open Filter Topology
set_option maxHeartbeats 1000000

inductive Cone : (ℝ → ℝ) → Prop
  | zero : Cone (fun _ => 0)
  | mon (n : ℕ) : Cone (fun t => t^(n+1))
  | add {f g} (hf : Cone f) (hg : Cone g) : Cone (fun t => f t + g t)
  | scale {f} {c : ℝ} (hc : 0 ≤ c) (hf : Cone f) : Cone (fun t => c*f t)

lemma Cone.monomial {f} (h : Cone f) (n : ℕ) : Cone (fun t => t^(n+1)*f t) := by
  induction h with
  | zero => simpa only [mul_zero] using Cone.zero
  | mon m =>
    simpa only [← pow_add] using Cone.mon (n+1+m)
  | add _ _ h k => simpa only [mul_add] using h.add k
  | @scale f c hc hf ih =>
    simp_rw [mul_left_comm _ c]
    exact ih.scale hc

lemma Cone.mul {f g} (hf : Cone f) (hg : Cone g) : Cone (fun t => f t * g t) := by
  induction hf with
  | zero => simpa only [zero_mul] using Cone.zero
  | mon n => exact hg.monomial n
  | add _ _ h k => simpa only [add_mul] using h.add k
  | scale hc _ ih => simpa only [mul_assoc] using ih.scale hc

def trunc : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => (x+(trunc n x)^2)/2

lemma trunc_cone (n) : Cone (trunc n) := by
  induction n with
  | zero => exact Cone.zero
  | succ n ih =>
    have ht : Cone (fun x => x) := by simpa using Cone.mon 0
    have he : trunc (n+1) = fun x => (1/2 : ℝ)*(x+trunc n x*trunc n x) := by
      funext x;rw [trunc];ring
    rw [he]
    exact (ht.add (ih.mul ih)).scale (by norm_num)

lemma trunc_abs (n) {x : ℝ} (hx : |x| ≤ 1) : |trunc n x| ≤ trunc n 1 := by
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    rw [trunc,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hx
      (by rw [abs_of_nonneg (sq_nonneg _)];exact sq_le_sq.mpr (ih.trans (le_abs_self _))))) (by norm_num)

lemma trunc_one (n : ℕ) : 1-2/((n:ℝ)+2) ≤ trunc n 1 ∧ trunc n 1 ≤ 1 := by
  induction n with
  | zero => norm_num [trunc]
  | succ n ih =>
    have hp := (abs_nonneg _).trans (trunc_abs n (by norm_num : |(1:ℝ)|≤1))
    rw [trunc,Nat.cast_succ]
    refine ⟨?_,by nlinarith [ih.2]⟩
    have hn : 0 ≤ 1-2/((n:ℝ)+2) := by
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      simp
    have hu : 1-2/((n:ℝ)+1+2) ≤ (1+(1-2/(n+2))^2)/2 := by
      field_simp
      nlinarith
    exact hu.trans (by linarith only [pow_le_pow_left₀ hn ih.1 2])

def saving (x : ℝ) := 1-Real.sqrt (1-x)
lemma saving_abs {x : ℝ} (hx : |x| ≤ 1) : |saving x| ≤ 1 := by
  unfold saving
  have h := abs_le.mp hx
  rw [abs_le]
  constructor <;> nlinarith [Real.sqrt_nonneg (1-x),Real.sq_sqrt (by linarith : 0≤1-x)]

lemma trunc_error (n) {x : ℝ} (hx : |x| ≤ 1) : |saving x-trunc n x| ≤ 1-trunc n 1 := by
  induction n with
  | zero => simpa [trunc] using saving_abs hx
  | succ n ih =>
    have he : saving x-trunc (n+1) x=(saving x-trunc n x)*(saving x+trunc n x)/2 := by
      rw [trunc];unfold saving
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr (le_trans (le_abs_self _) hx))]
    rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,trunc]
    have h := (abs_add_le _ _).trans (add_le_add (saving_abs hx) (trunc_abs n hx))
    linarith only [mul_le_mul ih h (abs_nonneg _) (sub_nonneg.mpr (trunc_one n).2)]

lemma trunc_limit {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun n => trunc n x) atTop (𝓝 (saving x)) := by
  have ht : Tendsto (fun n : ℕ => (2:ℝ)/((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => by
      change (n:ℝ) ≤ n+2;linarith) tendsto_natCast_atTop_atTop)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun n => dist_nonneg) _ ht
  intro n
  rw [dist_comm,Real.dist_eq]
  exact (trunc_error n hx).trans (by linarith [(trunc_one n).1])

end StarRatio

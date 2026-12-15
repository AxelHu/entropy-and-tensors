import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
/-! The strict Hardy obstruction, proved by logarithmic derivatives. -/
noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

/-- Completing the square in the logarithmic derivative. -/
lemma riccati {x y u f c : ℝ} (hx : 0 < x) (hy : 0 < y) (hf : c*y ≤ f) :
    ((1*u + x*(-(f / x^2)))*y - x*u*u) / y^2 + (c-1/4)*x⁻¹ ≤ 0 := by
  field_simp
  nlinarith [sq_nonneg (y-2*x*u), mul_le_mul_of_nonneg_right hf hy.le]

/-- A positive concave supersolution cannot span a long logarithmic interval. -/
lemma hardy_span {a b c : ℝ} {y u f : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (pos : ∀ x ∈ Icc a b, 0 < y x)
    (der1 : ∀ x ∈ Icc a b, HasDerivAt y (u x) x)
    (der2 : ∀ x ∈ Icc a b, HasDerivAt u (-(f x / x^2)) x)
    (hf : ∀ x ∈ Icc a b, c*y x ≤ f x)
    (left : a*u a ≤ y a) (right : 0 ≤ u b) :
    (c-1/4)*(Real.log b - Real.log a) ≤ 1 := by
  let q := fun x => (x*u x) / y x + (c-1/4)*Real.log x
  let p := fun x => ((1*u x + x*(-(f x / x^2)))*y x - x*u x*u x) / (y x)^2 + (c-1/4)*x⁻¹
  have H (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt q (p x) x := by
    have hg : 0 < x := ha.trans_le hx.1
    exact ((((hasDerivAt_id' x).mul (der2 x hx)).div (der1 x hx) (pos x hx).ne').add
      ((Real.hasDerivAt_log hg.ne').const_mul (c-1/4)))
  have ht : AntitoneOn q (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := p) (convex_Icc _ _)
      (fun x hx => (H x hx).continuousAt.continuousWithinAt)
      (fun x hx => (H x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => riccati (ha.trans_le (show a ≤ x from (interior_subset hx).1))
          (pos x (interior_subset hx)) (hf x (interior_subset hx)))
  have hq := ht (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have low := div_nonneg (mul_nonneg (ha.le.trans hab) right) (pos b (right_mem_Icc.mpr hab)).le
  have upper : a*u a / y a ≤ 1 := (div_le_one (pos a (left_mem_Icc.mpr hab))).mpr left
  dsimp [q] at hq
  linarith

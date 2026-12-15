import DiagonalDimension.Rectangles
import DiagonalDimension.CodeDiameter
import DiagonalDimension.Carry

/-! Uniform count of the small grid cells occupied by typical anchors. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable {R : ℕ}

variable [Fintype I]

def anchor (r : ℝ) (w : W A n) := tag (fun i => Real.exp r * D.B w i)

omit [Fintype I] in
lemma anchor_near {r : ℝ} {x y : W A n} (h : D.anchor r x = D.anchor r y) (i : I) :
    |D.B x i - D.B y i| ≤ Real.exp (-r) := by
  rw [←mul_le_mul_iff_right₀ (Real.exp_pos r),←Real.exp_add,add_neg_cancel,Real.exp_zero,
    ←abs_of_pos (Real.exp_pos r),←abs_mul,mul_sub]
  exact same_cell (congrFun h i)

def room (T : Mask I n) (r b : ℝ) (i : I) := r + b - duration T i * D.chi i

lemma widths {S T : Mask I n} {r b : ℝ} (hr : D.Radius R) (ht : Antitone T)
    {x y : W A n} (hx : x ∈ D.typical S T b) (he : D.codes T y = D.codes T x) (i : I) :
    |Real.exp r * D.B y i - Real.exp r * D.B x i| ≤ 2*R*Real.exp (D.room T r b i) := by
  rw [←mul_sub,abs_mul,abs_of_pos (Real.exp_pos r),abs_sub_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (D.codes_width hr ht x y he.symm i)
    (Real.exp_pos r).le) ?_
  rw [mul_left_comm,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    unfold room
    linarith only [long_length hx i])) (by positivity)

lemma anchor_count (S T : Mask I n) (hr : D.Radius R) (ht : Antitone T) (r b : ℝ)
    (hp : ∀ i, 0 ≤ D.room T r b i) :
    (((D.typical S T b).image (D.anchor r)).card:ℝ) ≤
      rectFee I R * Real.exp (D.highPrice T + b + ∑ i, D.room T r b i) := by
  rw [Real.exp_add,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (D.codes_count S T b)
    (by unfold rectFee; positivity))
  apply fiber_cost
  intro x hx
  obtain ⟨t,hh,hc⟩ := rect_cost R _ hp (fun i => Real.exp r * D.B x i)
  exact ⟨t,hh,fun y _ he => hc _ (D.widths hr ht hx he)⟩

end DIFS

end DiagonalDimension

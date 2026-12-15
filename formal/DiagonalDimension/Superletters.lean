import DiagonalDimension.AnchorMass

/-! Choose a single word length for all marginal prices and the box overhead. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] {M h : ℕ}

/-- Fit all finitely many marginal rates into one common superletter length. -/
structure Ready (M h : ℕ) : Prop where
  pos : 0 < h
  long : 0 < M
  fee_le : M * boxFee I D.radius ≤ (h:ℝ)
  low : ∀ S, (h:ℝ) * (D.s S - 1/M) ≤ D.F S h
  high : ∀ T, D.E T h ≤ (h:ℝ) * (D.R T + 1/M)

open Filter

lemma prepare (hM : 0 < M) : ∃ h : ℕ, D.Ready M h := by
  have h₁ : ∀ᶠ h : ℕ in atTop, ∀ S, D.s S - 1/M < D.F S h / h :=
    eventually_all.mpr fun S => (D.F_limit S).eventually_const_lt (sub_lt_self _ (by positivity))
  have h₂ : ∀ᶠ h : ℕ in atTop, ∀ T, D.E T h / h < D.R T + 1/M :=
    eventually_all.mpr fun T => (D.E_limit T).eventually_lt_const (lt_add_of_pos_right _ (by positivity))
  have h₃ := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop
    (M * boxFee I D.radius))
  obtain ⟨h,hh,h₀,hl,hu⟩ := ((eventually_gt_atTop (0:ℕ)).and (h₃.and (h₁.and h₂))).exists
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hh
  refine ⟨h,hh,hM,h₀,fun S => ?_,fun T => ?_⟩
  · rw [mul_comm]
    exact ((lt_div_iff₀ hp).mp (hl S)).le
  · rw [mul_comm]
    exact ((div_lt_iff₀ hp).mp (hu T)).le

variable {D} (H : D.Ready M h)
include H

lemma Ready.repeat_cost :
    ∑ _ : Fin (n*M), ((h:ℝ) * (1/M)) = (n:ℝ)*h := by
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr H.long
  field_simp

lemma Ready.low_cost (S : Mask I (n*M)) :
    (h:ℝ) * (∑ j, D.s (S j)) - n*h ≤ (D.group H.pos).lowPrice S := by
  rw [mul_sum,←H.repeat_cost,←sum_sub_distrib,lowPrice]
  refine sum_le_sum fun j _ => ?_
  rw [D.fine_group,←mul_sub]
  exact H.low _

lemma Ready.high_cost (S : Mask I (n*M)) :
    (D.group H.pos).highPrice S ≤ (h:ℝ) * (∑ j, D.R (S j)) + n*h := by
  rw [mul_sum,←H.repeat_cost,←sum_add_distrib,highPrice]
  refine sum_le_sum fun j _ => ?_
  rw [D.full_group,←mul_add]
  exact H.high _

end DIFS

end DiagonalDimension

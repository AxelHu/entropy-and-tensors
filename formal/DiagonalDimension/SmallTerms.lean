import DiagonalDimension.RateLimit
import AffineOverlap.Dyadic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Vanishing costs, and the one-sided bounds at every finite word length. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Filter Topology

lemma budget_zero : Tendsto AffineOverlap.budget atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h := (h₁.const_mul 2).add (h₂.const_mul 8)
  unfold AffineOverlap.budget
  simpa only [AffineOverlap.q,pow_one,mul_zero,add_zero,add_mul,mul_assoc] using h

lemma log_zero : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
  have h₁ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  have h₂ := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 1
  have h := h₁.mul h₂
  simp only [Function.comp_def,id_eq,Nat.cast_add,Nat.cast_one,zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  field_simp

lemma log_small (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log ((n:ℝ)+1) < δ*n := by
  have h := log_zero.const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hδ,eventually_gt_atTop (0:ℕ)] with n he hn
  rw [←mul_div_assoc] at he
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp he

lemma small_fixed (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C < δ*n := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const hδ,
    eventually_gt_atTop (0:ℕ)] with n he hn
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp he


variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable (S : Finset I)

lemma exact_floor (hn : 0 < n) : D.R S * n ≤ D.E S n :=
  (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp <|
    (D.E_sub S).lim_le_div (D.E_bdd S) hn.ne'

lemma finite_le [Fintype I] (hn : 0 < n) : D.F S n ≤ D.s S * n + D.cost := by
  have h := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp <|
    (D.F_sub S).lim_le_div (D.F_bdd S) hn.ne'
  unfold s
  linarith

end DIFS

end DiagonalDimension

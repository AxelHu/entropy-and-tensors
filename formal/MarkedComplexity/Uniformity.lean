import MarkedComplexity.Derivative
import Mathlib.Tactic.Positivity

namespace MarkedComplexity
open Finset Filter
open scoped BigOperators ComplexConjugate Topology

variable {n : ℕ}

noncomputable def cube (f : Word n → ℂ) : ℂ :=
  𝔼 x, 𝔼 a, 𝔼 b, f x * conj (f (x+a)) * conj (f (x+b)) * f (x+a+b)

noncomputable def U₂ (f : Word n → ℂ) : ℝ := ‖cube f‖ ^ ((4 : ℝ)⁻¹)

theorem cube_main (n : ℕ) : cube (n := n) main = ((2 : ℂ) ^ n)⁻¹ := by
  unfold cube
  simp only [derivative, Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card]
  rw [sum_eq_single 0]
  · have hp (b : Word n) : polar 0 b = 0 := by simp [polar,bit]
    simp [hp, ZMod.card, Word, F]
  · exact fun a _ ha ↦ cancel ha
  · simp

theorem norm_U (n : ℕ) :
    U₂ (n := n) main = ((2 : ℝ) ^ n)⁻¹ ^ ((4 : ℝ)⁻¹) := by
  simp [U₂, cube_main]

theorem fourth (n : ℕ) :
    U₂ (n := n) main ^ 4 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [norm_U]
  simpa only [Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (x := ((2 : ℝ) ^ n)⁻¹) (n := 4) (by positivity) (by decide)

theorem decay : Tendsto (fun n ↦ U₂ (n := n) main) atTop (𝓝 0) := by
  simp_rw [norm_U]
  have h := (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))).rpow_const
      (p := (4 : ℝ)⁻¹) (Or.inr (by positivity))
  simpa [Function.comp_def] using h

theorem violate {n : ℕ} (hn : 1 ≤ n) (u : ℝ) (hu : 0 < u) :
    U₂ (n := n) main ^ u < ‖Λ (n := n) main tests‖ := by
  rw [average, norm_one, norm_U]
  have ha : 1 < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
  exact Real.rpow_lt_one (by positivity)
    (Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha) (by positivity)) hu

end MarkedComplexity

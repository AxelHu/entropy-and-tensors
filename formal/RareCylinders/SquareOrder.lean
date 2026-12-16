import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Archimedean

/-! A square-root clock: choosing the next order and charging one time step. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

/-- An integer target order is not lost to rounding above the final cutoff. -/
theorem choose_order {j : ℕ} {R : ℝ} (hR : 0 ≤ R) (h1 : R ≤ 1)
    (hcut : 4 ≤ (j:ℝ)^2 * R) :
    ∃ h : ℕ, 0 < h ∧ 2*h ≤ j ∧
      (h:ℝ)^2 ≤ (j:ℝ)^2*R ∧ j * Real.sqrt R ≤ 4 * h := by
  have hs : (j * Real.sqrt R)^2 = (j:ℝ)^2 * R := by
    rw [mul_pow,Real.sq_sqrt hR]
  have hj : 2 ≤ j * Real.sqrt R :=
    le_of_sq_le_sq (by linarith) (by positivity)
  have hj' : j * Real.sqrt R ≤ (j:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr h1)
      (show (0:ℝ) ≤ j by positivity)
  let h := ⌊(j * Real.sqrt R)/2⌋₊
  have hh : (h:ℝ) ≤ (j * Real.sqrt R)/2 := Nat.floor_le (by positivity)
  have h' : (j * Real.sqrt R)/2 < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 0 < (h:ℝ) := by linarith
  have hn : 0 < h := by exact_mod_cast hp
  have ho : 1 ≤ (h:ℝ) := by exact_mod_cast (show 1 ≤ h from hn)
  have hu : 2 * (h:ℝ) ≤ j := by linarith
  refine ⟨h, hn, by exact_mod_cast hu, ?_, by linarith⟩
  rw [← hs]
  exact pow_le_pow_left₀ hp.le (by linarith) _

theorem charge_step {j h : ℕ} {a T R S : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hS : 0 ≤ S) (hR : 0 < R) (hsr : S ≤ R)
    (hsel : j * Real.sqrt R ≤ 4 * h) (cost : a * h ≤ T * (R - S)) :
    a * j ≤ 8 * T * (Real.sqrt R - Real.sqrt S) := by
  have ht : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hd : 0 ≤ Real.sqrt R - Real.sqrt S := sub_nonneg.mpr (Real.sqrt_le_sqrt hsr)
  apply le_of_mul_le_mul_right _ ht
  have e : T * (R - S) =
      T * (Real.sqrt R - Real.sqrt S) * (Real.sqrt R + Real.sqrt S) := by
    nth_rw 1 [← Real.sq_sqrt hR.le, ← Real.sq_sqrt hS]
    ring
  have z : 0 ≤ T * (Real.sqrt R - Real.sqrt S)^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hsel ha.le, cost, e, z]

end RareCylinders

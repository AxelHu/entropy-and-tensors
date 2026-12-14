import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The additive price, coherent-flag catalyst, and dichotomy of moments.
The semiring identity never uses cancellation of tensor factors.
-/
namespace CatalyticCodes

def flags {M : Type*} [CommSemiring M] (a b : M) :=
  a * ((a ^ 2)^3 + (a ^ 2)^2 * b + a ^ 2 * b^2 + b^3)

theorem catalyst {M : Type*} [CommSemiring M] (a b : M) (nine : a^9 = a*b^4) :
    a^2 * flags a b = b * flags a b := by
  unfold flags
  calc
    _ = a^9 + a*(a^6*b + a^4*b^2 + a^2*b^3) := by ring
    _ = _ := by rw [nine]; ring

theorem price (a b : ℝ) (nine : 9*a = a + 4*b) : 2*a = b := by linarith

theorem dichotomy (z : ℂ) (b : ℝ) (hb : 0 ≤ b) (nine : z^9 = z*(b:ℂ)^4) :
    z = 0 ∨ (z^8 = (b:ℂ)^4 ∧ ‖z‖^2 = b) := by
  by_cases h : z = 0
  · exact Or.inl h
  right
  have a : z^8 = (b:ℂ)^4 := mul_left_cancel₀ h (by rw [← nine]; ring)
  refine ⟨a, ?_⟩
  have t := congrArg norm a
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb] at t
  exact pow_left_inj₀ (sq_nonneg _) hb (by decide : (4 : ℕ) ≠ 0) |>.mp
    (by rw [← pow_mul];exact t)

end CatalyticCodes

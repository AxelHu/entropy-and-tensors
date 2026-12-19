import SidonLog

open Finset Real
open SidonLog SidonLog.Growth

namespace SidonLog.GrowthStatement

/-- The all-cutoff logarithmic comparison, given the paper's
encoded levels and the proved-on-paper prescribed layer sizes. -/
theorem realized_prime_growth (n₀ : ℕ) (n8 : 8≤n₀) (c C : ℝ) (cp : 0<c) (Cp : 0<C)
    (layers : ℕ→Finset ℕ)
    (points : ∀ k z,z∈layers k → ∃ b t : ℕ,
      b<2^(n₀+8*k) ∧ t<2^(n₀+8*k) ∧ z=LevelTests.levelPoint (n₀+8*k) b t)
    (sizes : ∀ k,c*proxy exponent (13*Real.sqrt 2-17) (n₀+8*k)≤(layers k).card ∧
      ((layers k).card:ℝ)≤C*proxy exponent (13*Real.sqrt 2-17) (n₀+8*k)) :
    ∃ l u : ℝ,0<l ∧ 0<u ∧ ∃ X : ℕ,∀ x≥X,∃ S : Finset ℕ,
      (∀ z,z∈S ↔ z≤x ∧ ∃ j,z∈layers j) ∧
      l*((x:ℝ)^exponent/(log x)^(13*Real.sqrt 2-17))≤S.card ∧
      (S.card:ℝ)≤u*((x:ℝ)^exponent/(log x)^(13*Real.sqrt 2-17)) := by
  convert count_encoded 1 (Or.inr rfl) n₀ n8 c C cp Cp layers points
    (by simpa only [logPrice_one] using sizes) using 1
  rw [logPrice_one]

theorem realized_integer_growth (n₀ : ℕ) (n8 : 8≤n₀) (c C : ℝ) (cp : 0<c) (Cp : 0<C)
    (layers : ℕ→Finset ℕ)
    (points : ∀ k z,z∈layers k → ∃ b t : ℕ,
      b<2^(n₀+8*k) ∧ t<2^(n₀+8*k) ∧ z=LevelTests.levelPoint (n₀+8*k) b t)
    (sizes : ∀ k,c*proxy exponent (7*Real.sqrt 2-9) (n₀+8*k)≤(layers k).card ∧
      ((layers k).card:ℝ)≤C*proxy exponent (7*Real.sqrt 2-9) (n₀+8*k)) :
    ∃ l u : ℝ,0<l ∧ 0<u ∧ ∃ X : ℕ,∀ x≥X,∃ S : Finset ℕ,
      (∀ z,z∈S ↔ z≤x ∧ ∃ j,z∈layers j) ∧
      l*((x:ℝ)^exponent/(log x)^(7*Real.sqrt 2-9))≤S.card ∧
      (S.card:ℝ)≤u*((x:ℝ)^exponent/(log x)^(7*Real.sqrt 2-9)) := by
  convert count_encoded 0 (Or.inl rfl) n₀ n8 c C cp Cp layers points
    (by simpa only [logPrice_zero] using sizes) using 1
  rw [logPrice_zero]

end SidonLog.GrowthStatement

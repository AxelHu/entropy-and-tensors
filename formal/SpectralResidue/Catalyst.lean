import SpectralResidue.FiveAmp

/-! Finite auxiliary systems in arbitrary normalized pure states. -/
namespace SpectralResidue
open Finset
open scoped ComplexConjugate

variable {I J : Type*} [Fintype I] [Fintype J] {k : ℕ}

lemma coefficient_bound {c : I → ℂ} {d : J → ℂ}
    (hc : ∑ i, ‖c i‖ ^ 2 ≤ 1) (hd : ∑ j, ‖d j‖ ^ 2 ≤ 1) {g : I × J → ℂ} :
    ‖∑ u, c u.1 * conj (d u.2) * g u‖ ^ 4 ≤
    ((Fintype.card I : ℝ) * Fintype.card J) * ∑ u, ‖g u‖ ^ 4 := by
  have h : ∑ u : I × J, (‖c u.1‖ * ‖d u.2‖) ^ 2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow, ← mul_sum, ← sum_mul]
    exact mul_le_one₀ hc (sum_nonneg fun _ _ ↦ sq_nonneg _) hd
  have ht : ‖∑ u, c u.1 * conj (d u.2) * g u‖ ≤
      ∑ u, (‖c u.1‖ * ‖d u.2‖) * ‖g u‖ := by
    simpa only [norm_mul, RCLike.norm_conj] using
      norm_sum_le univ (fun u : I × J ↦ c u.1 * conj (d u.2) * g u)
  have h₂ := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ _ _).trans <|
      mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ sq_nonneg _) h)
  have h₃ := sum_mul_sq_le_sq_mul_sq univ (fun _ : I × J ↦ (1:ℝ)) (fun u ↦ ‖g u‖ ^ 2)
  simp only [one_mul, one_pow, ← pow_mul, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Nat.cast_mul] at h₃
  rw [show 4 = 2 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) h₂ 2).trans h₃

namespace Five

/-- Auxiliary input and output indices are global basis strings. For each
pair of strings only a column contraction is required at each site. -/
noncomputable def withAux (c : I → ℂ) (d : J → ℂ)
    (M N : I × J → MatrixFamily k) : ℂ :=
  ∑ u, c u.1 * conj (d u.2) * amplitude (M u) (N u)

theorem withAux_bound {c : I → ℂ} {d : J → ℂ}
    (hc : ∑ i, ‖c i‖ ^ 2 ≤ 1) (hd : ∑ j, ‖d j‖ ^ 2 ≤ 1)
    {M N : I × J → MatrixFamily k} (hM : ∀ u, Column (M u)) (hN : ∀ u, Column (N u)) :
    ‖withAux c d M N‖ ^ 4 ≤
      ((Fintype.card I : ℝ) * Fintype.card J)^2 * ((5 : ℝ)^k)⁻¹ := by
  refine (coefficient_bound (g := fun u ↦ amplitude (M u) (N u)) hc hd).trans ?_
  have hs := sum_le_sum (s := univ) fun u _ ↦ ten_party (hM u) (hN u)
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul] at hs
  rw [sq, mul_assoc ((Fintype.card I : ℝ) * Fintype.card J)]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end Five
end SpectralResidue

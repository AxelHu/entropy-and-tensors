import PadicOverlap.Cell

/-! Two independent samples: small overlap from sparse masks and little off-mask error. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {B : Type*} [Fintype B] (ν : Law B)

lemma cauchy_event (E : Finset B) (f : B → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ E, ν.p b * Real.sqrt (f b))^2 ≤ ν.mass E * ∑ b ∈ E, ν.p b * f b := by
  let g (b) := ν.p b * f b
  have hg (b) : 0 ≤ g b := mul_nonneg (ν.nn b) (hf b)
  have h := Real.sum_sqrt_mul_sqrt_le E ν.nn hg
  have hx (b) : Real.sqrt (ν.p b) * Real.sqrt (g b) = ν.p b * Real.sqrt (f b) := by
    unfold g
    rw [Real.sqrt_mul (ν.nn _), ← mul_assoc, Real.mul_self_sqrt (ν.nn _)]
  simp_rw [hx] at h
  have ht := pow_le_pow_left₀ (sum_nonneg (s := E) fun b _ =>
    mul_nonneg (ν.nn b) (Real.sqrt_nonneg _)) h 2
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun b _ => ν.nn b), Real.sq_sqrt (sum_nonneg fun b _ => hg b)] at ht
  exact ht

lemma mass_le_one (E : Finset B) : ν.mass E ≤ 1 := by
  rw [← ν.total]
  exact sum_le_univ_sum_of_nonneg fun b => ν.nn b

lemma masked_cauchy (E : Finset B) (f : B → ℝ) (hf : ∀ b, 0 ≤ f b)
    (δ : ℝ) (he : ν.mass E ≤ δ) :
    (∑ b, ν.p b * Real.sqrt (f b))^2 ≤
      2*δ*(∑ b, ν.p b * f b) + 2*∑ b ∈ Eᶜ, ν.p b * f b := by
  have hg (b) : 0 ≤ ν.p b * f b := mul_nonneg (ν.nn b) (hf b)
  have h₀ := (ν.cauchy_event E f hf).trans (mul_le_mul he
    (sum_le_univ_sum_of_nonneg hg) (sum_nonneg fun b _ => hg b) ((ν.mass_nn E).trans he))
  have h₁ := (ν.cauchy_event Eᶜ f hf).trans (mul_le_mul_of_nonneg_right
    (ν.mass_le_one _) (sum_nonneg fun b _ => hg b))
  rw [← sum_add_sum_compl E (fun b => ν.p b * Real.sqrt (f b))]
  nlinarith [sq_nonneg ((∑ b ∈ E, ν.p b * Real.sqrt (f b)) -
    (∑ b ∈ Eᶜ, ν.p b * Real.sqrt (f b)))]

/-- The mean sum of square-root pair costs for two iid parameters. -/
theorem overlap_sparse (e : ℕ → B → ℝ) (A : ℕ → Finset B) (n : ℕ)
    (δ M ε : ℝ) (hn : ∀ t b, 0 ≤ e t b) (hd : 0 ≤ δ)
    (sparse : ∀ t < n, ν.mass (A t) ≤ δ)
    (total_error : ∑ t ∈ range n, ∑ b, ν.p b * e t b ≤ M)
    (outside : ∑ t ∈ range n, ∑ b ∈ (A t)ᶜ, ν.p b * e t b ≤ ε) :
    ∑ t ∈ range n, (∑ b, ν.p b * Real.sqrt (e t b))^2 ≤ 2*δ*M + 2*ε := by
  calc
    _ ≤ ∑ t ∈ range n, (2*δ*(∑ b, ν.p b * e t b) +
        2*∑ b ∈ (A t)ᶜ, ν.p b * e t b) :=
      sum_le_sum fun t ht => ν.masked_cauchy _ _ (hn t) _ (sparse t (mem_range.mp ht))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left total_error (by positivity))
        (mul_le_mul_of_nonneg_left outside (by norm_num))

end Law

end PadicOverlap

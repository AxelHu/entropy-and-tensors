import MarkedComplexity.CS

/-! A three-direction Cauchy--Schwarz bound with the normalized cube convention. -/
namespace MarkedComplexity
open Finset
open scoped BigOperators ComplexConjugate

lemma positive_mean {I : Type*} [Fintype I] (f : I → ℂ)
    (h : ∀ i, (‖f i‖ : ℂ) = f i) : (‖𝔼 i, f i‖ : ℂ) = 𝔼 i, f i := by
  have he : (𝔼 i, f i) = ((𝔼 i, ‖f i‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]; exact expect_congr rfl fun i _ ↦ (h i).symm
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (expect_nonneg fun i _ ↦ norm_nonneg _)]

lemma mean_sq {I : Type*} [Fintype I] [Nonempty I] (f g : I → ℂ)
    (h : ∀ i, ‖f i‖ ^ 2 ≤ ‖g i‖) (hg : ∀ i, (‖g i‖ : ℂ) = g i) :
    ‖𝔼 i, f i‖ ^ 2 ≤ ‖𝔼 i, g i‖ := by
  have he : (𝔼 i, g i) = ((𝔼 i, ‖g i‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]; exact expect_congr rfl fun i _ ↦ (hg i).symm
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (expect_nonneg fun i _ ↦ norm_nonneg _)]
  have c := expect_mul_sq_le_sq_mul_sq univ (fun _ : I ↦ (1 : ℝ)) (fun x ↦ ‖f x‖)
  simp only [one_mul, one_pow, Fintype.expect_const] at c
  exact (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans
    (c.trans (expect_le_expect fun i _ ↦ h i))

variable {X H : Type*} [AddCommGroup X] [Fintype X] [AddCommGroup H] [Fintype H]

lemma pos (v : H →+ X) (f : X → ℂ) :
    (‖𝔼 h, 𝔼 x, diff (v h) f x‖ : ℂ) = 𝔼 h, 𝔼 x, diff (v h) f x := by
  rw [← diagonal, ← Complex.ofReal_expect, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (expect_nonneg fun x _ ↦ sq_nonneg _)]

theorem triple (l m r : H →+ X) {a b c : X → ℂ}
    (ha : Small a) (ha' : Fixed l a)
    (hb : Small b) (hb' : Fixed m b)
    (hc : Small c) (hc' : Fixed r c)
    (f : X → ℂ) :
    ‖𝔼 x, a x * (b x * (c x * f x))‖ ^ 8 ≤
    ‖𝔼 h, 𝔼 i, 𝔼 j, 𝔼 x, diff (r j) (diff (m i) (diff (l h) f)) x‖ := by
  have H₁ := compact_cs l ha ha' (fun x ↦ b x * (c x * f x))
  simp only [diff_mul] at H₁
  have H₂ (h : H) := compact_cs m (hb.diff (l h)) (hb'.diff (l h))
    (fun x ↦ diff (l h) c x * diff (l h) f x)
  simp only [diff_mul] at H₂
  have H₃ (h i : H) := compact_cs r ((hc.diff (l h)).diff (m i))
    ((hc'.diff (l h)).diff (m i)) (diff (m i) (diff (l h) f))
  have h₂ := mean_sq _ _ H₂ (by
    intro h; simp_rw [← diff_mul]; exact pos m _)
  have h₃ := mean_sq _ _ (fun h ↦ mean_sq _ _ (H₃ h) (fun i ↦ pos r _))
    (fun h ↦ positive_mean _ (fun i ↦ pos r _))
  rw [show 8 = 2 * 2 * 2 by decide, pow_mul, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _)
    ((pow_le_pow_left₀ (sq_nonneg _) H₁ 2).trans h₂) 2).trans h₃

end MarkedComplexity

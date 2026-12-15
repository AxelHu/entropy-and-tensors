import SpectralResidue.Cross

/-! The two-stage averaging argument on the glued pair space. -/
namespace SpectralResidue
open Finset
open scoped BigOperators ComplexConjugate

variable {W S T X Y : Type*} [Fintype W] [Fintype S] [Fintype T] [Fintype X] [Fintype Y]
  [Nonempty W] [Nonempty S] [Nonempty T] [Nonempty X] [Nonempty Y]

def Split (K : S → T → ℂ) (g : S → T → ℂ) : Prop :=
  ∃ (a : S → ℂ) (b : T → ℂ), (∀ s, ‖a s‖ ≤ 1) ∧ (∀ t, ‖b t‖ ≤ 1) ∧
    ∀ s t, g s t = a s * (K s t * b t)

lemma split_translates (g : W → ℂ) (τ : S → T → W ≃ W)
    (K : S → T → ℂ) (hK : Orthogonal K)
    (hs : ∀ w, Split K fun s t ↦ g (τ s t w)) :
    ‖𝔼 w, g w‖ ^ 2 ≤ (Fintype.card T : ℝ)⁻¹ := by
  have hμ : (𝔼 w, g w) = 𝔼 w, 𝔼 s, 𝔼 t, g (τ s t w) := by
    have he (s : S) (t : T) : (𝔼 w, g (τ s t w)) = 𝔼 w, g w :=
      Fintype.expect_equiv (τ s t) _ _ fun _ ↦ rfl
    rw [expect_comm]
    simp_rw [show ∀ s, (𝔼 w, 𝔼 t, g (τ s t w)) = 𝔼 w, g w from
      fun s ↦ by rw [expect_comm]; simp_rw [he]; simp]
    simp
  rw [hμ]
  have h := first_cs (fun _ : W ↦ 1) (fun w ↦ 𝔼 s, 𝔼 t, g (τ s t w)) (by simp)
  simp only [one_mul] at h
  refine h.trans <| expect_le univ_nonempty fun w _ ↦ ?_
  obtain ⟨a,b,ha,hb,hg⟩ := hs w
  simp_rw [hg]
  exact cross_mean K hK a b ha hb

def paired (f : X → Y → ℂ) (w : X × Y × Y) := f w.1 w.2.1 * conj (f w.1 w.2.2)

lemma fourth_power (a : X → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) (f : X → Y → ℂ)
    (τ : S → T → (X × Y × Y) ≃ (X × Y × Y)) (K : S → T → ℂ) (hK : Orthogonal K)
    (hs : ∀ w, Split K fun s t ↦ paired f (τ s t w)) :
    ‖𝔼 x, 𝔼 y, a x * f x y‖ ^ 4 ≤ (Fintype.card T : ℝ)⁻¹ := by
  have hp : (𝔼 w, paired f w) = ((𝔼 x, ‖𝔼 y, f x y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect, ← univ_product_univ, expect_product]
    simp_rw [← univ_product_univ, expect_product, normSq_pair, paired]
  have h := split_translates (paired f) τ K hK hs
  rw [hp, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  simp_rw [← mul_expect]
  rw [show 4 = 2 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (first_cs a _ ha) 2).trans h

end SpectralResidue

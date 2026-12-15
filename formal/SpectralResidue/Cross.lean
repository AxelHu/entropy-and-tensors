import SpectralResidue.Average

/-! A flat orthogonal kernel against two bounded tests. -/
namespace SpectralResidue
open Finset
open scoped BigOperators ComplexConjugate

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def Orthogonal (K : X → Y → ℂ) : Prop :=
  (∀ s t, ‖K s t‖ ≤ 1) ∧
  ∀ t t', t ≠ t' → (𝔼 s, K s t * conj (K s t')) = 0

lemma cross_mean (K : X → Y → ℂ) (hK : Orthogonal K)
    (a : X → ℂ) (b : Y → ℂ) (ha : ∀ s, ‖a s‖ ≤ 1) (hb : ∀ t, ‖b t‖ ≤ 1) :
    ‖𝔼 s, 𝔼 t, a s * (K s t * b t)‖ ^ 2 ≤ (Fintype.card Y : ℝ)⁻¹ := by
  classical
  simp_rw [← Finset.mul_expect]
  refine (first_cs a _ ha).trans <| sq_average_control _ ?_
  simp_rw [normSq_pair]
  rw [expect_comm]
  refine mean_bound fun t ↦ ?_
  rw [expect_comm]
  rw [Fintype.expect_eq_sum_div_card]
  rw [sum_eq_single t]
  · rw [norm_div, Complex.norm_natCast]
    refine (div_le_div_of_nonneg_right (mean_bound (b := 1) fun s ↦ ?_) (by positivity)).trans ?_
    · rw [norm_mul, RCLike.norm_conj, norm_mul]
      have h : ‖K s t‖ * ‖b t‖ ≤ 1 := mul_le_one₀ (hK.1 s t) (norm_nonneg _) (hb t)
      exact mul_le_one₀ h (by positivity) h
    · simp
  · intro u _ hut
    simp_rw [map_mul]
    have he (s : X) : K s t * b t * (conj (K s u) * conj (b u)) =
        (K s t * conj (K s u)) * (b t * conj (b u)) := by ring
    simp_rw [he, ← expect_mul, hK.2 t u (Ne.symm hut), zero_mul]
  · simp

end SpectralResidue

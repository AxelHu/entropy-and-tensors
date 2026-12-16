import TriangularRates.Guard

/-! Variance comparison with unknown bounded suffix, after centring the three coordinates. -/
noncomputable section
namespace TriangularRates
open Finset
open scoped Classical

variable {ι : Type*} (s : Finset ι) (w ξ τ ω : ι → ℝ)

def energy := ∑ i ∈ s, w i * sq (ξ i) (τ i) (ω i)

def observed (x t u v : ℝ) :=
   ∑ i ∈ s, w i * (probe x t u v (ξ i) (τ i) (ω i))^2

def score (x t u v ε : ℝ) :=
   max 0 (observed s w ξ τ ω x t u v/2 - ε^2*energy s w ξ τ ω)

lemma obs_nn (hw : ∀ i ∈ s, 0 ≤ w i) (x t u v : ℝ) :
    0 ≤ observed s w ξ τ ω x t u v :=
  sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))

theorem score_le (hw : ∀ i ∈ s, 0 ≤ w i)
    (x t u v e f ε : ℝ) (he : e^2+f^2 ≤ ε^2) :
    score s w ξ τ ω x t u v ε ≤ observed s w ξ τ ω x t (u+e) (v+f) := by
  apply max_le (obs_nn s w ξ τ ω hw _ _ _ _)
  unfold observed energy
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  linarith [mul_le_mul_of_nonneg_left
    (guard_robust x t u v e f ε (ξ i) (τ i) (ω i) he) (hw i hi)]

theorem certificate (x₀ t₀ x₁ t₁ x₂ t₂ : ℝ)
    (ha : area x₀ t₀ x₁ t₁ x₂ t₂ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x t ε : ℝ, x^2 ≤ 1 → t^2 ≤ 1 → 12*ε^2 ≤ c →
    ∀ (s : Finset ι) (w ξ τ ω : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) →
    c/4 * energy s w ξ τ ω ≤
      score s w ξ τ ω x t x₀ t₀ ε + score s w ξ τ ω x t x₁ t₁ ε +
       score s w ξ τ ω x t x₂ t₂ ε := by
  obtain ⟨c,hc,frame⟩ := uniform_frame x₀ t₀ x₁ t₁ x₂ t₂ ha
  refine ⟨c,hc,?_⟩
  intro x t ε hx ht hε s w ξ τ ω hw
  have h : c * energy s w ξ τ ω ≤
      observed s w ξ τ ω x t x₀ t₀ + observed s w ξ τ ω x t x₁ t₁ +
      observed s w ξ τ ω x t x₂ t₂ := by
    unfold energy observed
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hf := frame x t hx ht (ξ i) (τ i) (ω i)
    unfold sq at hf ⊢
    linarith [mul_le_mul_of_nonneg_left hf (hw i hi)]
  have he : 0 ≤ energy s w ξ τ ω :=
    sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nn _ _ _))
  unfold score
  refine le_trans ?_ (add_le_add (add_le_add (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _))
  linarith [mul_le_mul_of_nonneg_right hε he]

end TriangularRates

import AdditiveGrowth

/-!
The three main conclusions, in Lean and mathlib notation.
Run after building AdditiveGrowth:
  lake env lean -t0 -DwarningAsError=true papers/additive-growth/Statement.lean
-/

open Finset
open scoped Classical Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem finite_power_growth (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c > (0:ℝ), ∀ (s : ℝ) (A B : Finset E), A.Nonempty → B.Nonempty →
      (∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → s ≤ dist x x') →
      (∀ b ∈ B, ∀ v : E, v ≠ 0 → s ≤ ‖v‖ → ∃ j ≤ m,
        ∀ b' ∈ B, ε * ‖v‖ < dist (b + j • v) b') →
      (#B : ℝ) * (#A : ℝ) ^ c ≤ #(B+A) :=
  AdditiveGrowth.scale_growth m he

theorem metric_growth_criterion (Y : Set E) :
    (∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ (A B U : Finset E) (s : ℝ),
      0 < s → A.Nonempty → B.Nonempty →
      (∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → s ≤ dist x x') →
      (∀ x ∈ B, ∀ x' ∈ B, x ≠ x' → s ≤ dist x x') → ↑B ⊆ Y →
      (∀ x ∈ B+A, ∃ u ∈ U, dist x u ≤ s) → (#B:ℝ)*(#A:ℝ)^c ≤ C * #U)
    ↔ (∃ m : ℕ, ∃ ε > (0:ℝ), ∀ y ∈ Y, ∀ v : E, v ≠ 0 →
      ∃ j ≤ m, ∀ y' ∈ Y, ε * ‖v‖ < dist (y + j • v) y') :=
  AdditiveGrowth.criterion Y

theorem independent_perturbations (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c > (0:ℝ), ∃ K : ℝ, ∀ {ι : Type*} (I : Finset ι) (A : ι → Finset E)
      (B U : Finset E) (Y : Set E) (s : ℝ), 0 < s →
      B.Nonempty → (∀ i ∈ I, (A i).Nonempty) →
      (∀ x ∈ B, ∀ x' ∈ B, x ≠ x' → s ≤ dist x x') →
      (∀ i ∈ I, ∀ x ∈ A i, ∀ x' ∈ A i, x ≠ x' → s ≤ dist x x') →
      (∀ y ∈ Y, ∀ v : E, v ≠ 0 → ∃ j ≤ m, ∀ y' ∈ Y, ε * ‖v‖ < dist (y + j • v) y') →
      (∀ x ∈ B + ∑ i ∈ I, A i, ∃ y ∈ Y, dist x y ≤ ε*s/16) →
      (∀ x ∈ B + ∑ i ∈ I, A i, ∃ u ∈ U, dist x u ≤ s) →
        Real.log #B + c * ∑ i ∈ I, Real.log #(A i) ≤ Real.log #U + K :=
  AdditiveGrowth.uniform_many m he

#print axioms finite_power_growth
#print axioms metric_growth_criterion
#print axioms independent_perturbations

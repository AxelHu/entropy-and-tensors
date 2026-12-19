import Staircase

/-!
Direct formulation. All quantifiers, distances and covering requirements
in the statement use only Mathlib notation. The product topology and
Fréchet derivative are the usual ones in these two coordinates;
Euclidean constants, including for the derivative, are explicit.
-/

namespace SmoothCounterexample

theorem example_in_the_plane :
    let d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x y =>
      Real.sqrt ((x.1-y.1)^2+(x.2-y.2)^2)
    ∃ (f g : (ℝ × ℝ) → (ℝ × ℝ)) (K : Set (ℝ × ℝ)),
      IsCompact K ∧ K.Nontrivial ∧ K = f '' K ∪ g '' K ∧
      (∀ A : Set (ℝ × ℝ), IsCompact A → A.Nonempty → A = f '' A ∪ g '' A → A = K) ∧
      Disjoint (f '' K) (g '' K) ∧ Function.Surjective f ∧ Function.Surjective g ∧
      (∀ h ∈ ({f,g} : Set ((ℝ × ℝ) → (ℝ × ℝ))), ContDiff ℝ 1 h ∧
        LipschitzWith 1 (fderiv ℝ h) ∧
        (∀ x y, d x y ≤ 16384 * d (h x) (h y) ∧ d (h x) (h y) ≤ d x y / 4) ∧
        ∀ x y v, d (fderiv ℝ h x v) (fderiv ℝ h y v) ≤ 2 * d x y * d v 0) ∧
      (∀ z ∈ K, ∀ v : ℝ × ℝ,
        fderiv ℝ f z v = ((1/16:ℝ)*v.1, (1/16:ℝ)^3*v.2) ∧
        fderiv ℝ g z v = ((1/16:ℝ)^3*v.1, (1/16:ℝ)*v.2)) ∧
      (∀ C ε : ℝ, 0 < C → 0 < ε →
        ∃ z ∈ K, ∃ w ∈ K, ∃ R : ℝ, 0 < R ∧ R < ε ∧ R < d z w ∧
          ∀ x ∈ K, d z x ≤ R → d z x < C * R) ∧
      (∀ s c ε : ℝ, 0 < s → 0 < c → 0 < ε →
        ∃ z ∈ K, ∃ w ∈ K, ∃ R ρ : ℝ, 0 < ρ ∧ ρ < R ∧ R < ε ∧ R < d z w ∧
          ∃ P : Finset (ℝ × ℝ),
            (∀ x ∈ K, d z x ≤ R → ∃ y ∈ P, d y x < ρ) ∧
            (P.card : ℝ) < c * (R/ρ)^s) ∧
      ∀ θ : ℝ, 3/4 ≤ θ → θ < 1 → ∀ s c ε : ℝ, 0 < s → 0 < c → 0 < ε →
        ∃ z ∈ K, ∃ w ∈ K, ∃ R : ℝ, let ρ := R ^ θ⁻¹
          0 < ρ ∧ ρ < R ∧ R < ε ∧ R < d z w ∧
          ∃ P : Finset (ℝ × ℝ),
            (∀ x ∈ K, d z x ≤ R → ∃ y ∈ P, d y x < ρ) ∧
            (P.card : ℝ) < c * (R/ρ)^s := by
  exact ⟨Staircase.F, Staircase.G, Staircase.K, Staircase.K_compact,
    Staircase.K_nontrivial, Staircase.K_invariant, Staircase.K_unique,
    Staircase.K_strong, Staircase.onto.1, Staircase.onto.2,
    Staircase.regular_maps, Staircase.diagonal, Staircase.not_uniform, Staircase.lower_fails,
    Staircase.lower_spectrum_fails⟩

#print axioms example_in_the_plane

end SmoothCounterexample

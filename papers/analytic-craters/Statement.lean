import PowerCrust

/-!
Explicit maps, explicit Euclidean distance, and all properties in Mathlib
notation. There are no assumptions or external inputs to this theorem.
-/

namespace AnalyticCounterexample

theorem three_space :
    let p : ℝ := 1/4
    let f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x =>
      (p^2*x.1, p^8*x.2.1, p^3*x.2.2)
    let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x =>
      (p^2*(x.1^2/(1+x.1^2) + x.2.1), p-p^2*x.1, p+p^3*x.2.2)
    let d : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      Real.sqrt ((x.1-y.1)^2+(x.2.1-y.2.1)^2+(x.2.2-y.2.2)^2)
    ∃ K : Set (ℝ × ℝ × ℝ),
      IsCompact K ∧ K.Nontrivial ∧ K = f '' K ∪ g '' K ∧
      (∀ A : Set (ℝ × ℝ × ℝ), IsCompact A → A.Nonempty → A = f '' A ∪ g '' A → A = K) ∧
      Disjoint (f '' K) (g '' K) ∧
      (∀ h ∈ ({f,g} : Set ((ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ))),
        Function.Surjective h ∧ (∀ x, AnalyticAt ℝ h x) ∧
        ∀ x y, d x y ≤ 131072 * d (h x) (h y) ∧ d (h x) (h y) ≤ d x y / 4) ∧
      (∀ C ε : ℝ, 0 < C → 0 < ε →
        ∃ z ∈ K, ∃ w ∈ K, ∃ R : ℝ, 0 < R ∧ R < ε ∧ R < d z w ∧
          ∀ x ∈ K, d z x ≤ R → d z x < C * R) ∧
      ∀ s c ε : ℝ, 0 < s → 0 < c → 0 < ε →
        ∃ z ∈ K, ∃ w ∈ K, ∃ R ρ : ℝ, 0 < ρ ∧ ρ < R ∧ R < ε ∧ R < d z w ∧
          ∃ P : Finset (ℝ × ℝ × ℝ),
            (∀ x ∈ K, d z x ≤ R → ∃ y ∈ P, d y x < ρ) ∧
            (P.card : ℝ) < c * (R/ρ)^s := by
  exact ⟨PowerCrust.K, PowerCrust.K_compact, PowerCrust.K_nontrivial,
    PowerCrust.K_invariant, PowerCrust.K_unique, PowerCrust.K_strong,
    PowerCrust.global_bounds, PowerCrust.not_uniform, PowerCrust.lower_fails⟩

#print axioms three_space

end AnalyticCounterexample

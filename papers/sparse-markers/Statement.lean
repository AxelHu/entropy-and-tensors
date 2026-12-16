import SparseMarkers

/-!
An explicit real-analytic planar counterexample. Its single parameter is
specified by a recursive integer sequence; there are no external inputs.
The conclusion uses Euclidean distance and quantifies over lower covering
inequalities directly.
-/

namespace AnalyticPlane
open scoped Classical

theorem two_space :
    ∃ k : ℕ → ℕ, k 0 = 10 ∧ (∀ j, k (j+1) = 6*k j+6) ∧
    let r : ℝ := 1/1024
    let mark : ℕ → Prop := fun l => ∃ j, l=k j ∨ (j≠0 ∧ l=2*k j-1)
    let ξ : ℝ := 1-(1-r)*∑' n : ℕ, r^n * (if mark n then 1 else 0)
    let Q : ℝ × ℝ → ℝ := fun z => (z.1-ξ)^3/(1+(z.1-ξ)^2)+z.2
    let A : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun i z =>
      (r*z.1+(1-r)*i,r^6*z.2)
    let B : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun c z =>
      (c-r^4*Q z,(1-r)*r+r^4*(z.1-ξ))
    let maps : Set ((ℝ × ℝ) → (ℝ × ℝ)) := {A 0,A 1,B r,B (1/2)}
    let cover : Set (ℝ × ℝ) → Set (ℝ × ℝ) := fun S =>
      A 0 '' S ∪ A 1 '' S ∪ B r '' S ∪ B (1/2) '' S
    let d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x y =>
      Real.sqrt ((x.1-y.1)^2+(x.2-y.2)^2)
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K.Nontrivial ∧ K = cover K ∧
      (∀ S : Set (ℝ × ℝ), IsCompact S → S.Nonempty → S = cover S → S = K) ∧
      maps.Pairwise (fun f g => Disjoint (f '' K) (g '' K)) ∧
      (∀ f ∈ maps, Function.Surjective f ∧ (∀ x, AnalyticAt ℝ f x) ∧
        ∀ x y, d x y ≤ 2^61 * d (f x) (f y) ∧ d (f x) (f y) ≤ d x y / 4) ∧
      (∀ C ε : ℝ, 0 < C → 0 < ε →
        ∃ z ∈ K, ∃ w ∈ K, ∃ R : ℝ, 0 < R ∧ R < ε ∧ R < d z w ∧
          ∀ x ∈ K, d z x ≤ R → d z x < C * R) ∧
      ∀ s c ε : ℝ, 0 < s → 0 < c → 0 < ε →
        ∃ z ∈ K, ∃ w ∈ K, ∃ R ρ : ℝ, 0 < ρ ∧ ρ < R ∧ R < ε ∧ R < d z w ∧
          ∃ P : Finset (ℝ × ℝ),
            (∀ x ∈ K, d z x ≤ R → ∃ y ∈ P, d y x < ρ) ∧
            (P.card : ℝ) < c * (R/ρ)^s := by
  refine ⟨SparseMarkers.k,rfl,SparseMarkers.ks,?_⟩
  have e : SparseMarkers.ξ 0 = 1-(1-SparseMarkers.r)*
      ∑' n : ℕ, SparseMarkers.r^n * (if SparseMarkers.Mark n then 1 else 0) := by
    simp only [SparseMarkers.ξ,SparseMarkers.deficit,SparseMarkers.bit,Nat.zero_add]
  dsimp only
  unfold SparseMarkers.Mark SparseMarkers.h SparseMarkers.r at e
  rw [←e]
  exact ⟨SparseMarkers.K,SparseMarkers.K_compact,SparseMarkers.K_nontrivial,
    SparseMarkers.K_invariant,SparseMarkers.K_unique,SparseMarkers.K_strong,
    SparseMarkers.global_bounds,SparseMarkers.not_uniform,SparseMarkers.lower_fails⟩

#print axioms two_space

end AnalyticPlane

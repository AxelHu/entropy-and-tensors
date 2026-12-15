import SimilaritySlices

/-!
Hochman's Conjecture 1.3, arXiv:1503.09043, in ordinary Lean / mathlib notation.
Exact overlaps are witnessed by two different nonempty words of the same length.

Run after building SimilaritySlices:
  lake env lean -t0 -DwarningAsError=true papers/similarity-slices/Statement.lean
-/
open Module Filter Topology MeasureTheory Finset
open scoped Classical

theorem hochman_conjecture_1_3
    {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (r : A → ℝ) (U : A → E ≃ₗᵢ[ℝ] E) (b : A → E)
    (hr : ∀ a, 0 < r a) (hc : ∀ a, r a < 1)
    (hf : ∀ (z : E) (V : Submodule ℝ E),
      (∀ a x, x-z ∈ V → b a + r a • U a x - z ∈ V) → V = ⊤)
    (X : Set E) (hk : IsCompact X) (hn : X.Nonempty)
    (hx : X = ⋃ a, (fun x => b a + r a • U a x) '' X)
    (s : ℝ) (hs : 0 ≤ s) (ht : ∑ a, r a ^ s = 1) :
    dimH X = min (finrank ℝ E : ENNReal) (ENNReal.ofReal s) ∨
    (∃ n : ℕ, 0 < n ∧ ∃ v w : Fin n → A, v ≠ w ∧ ∀ x : E,
      (List.ofFn v).foldr (fun a y => b a + r a • U a y) x =
      (List.ofFn w).foldr (fun a y => b a + r a • U a y) x) ∨
    (∃ V : Submodule ℝ E, 0 < finrank ℝ V ∧ finrank ℝ V < finrank ℝ E ∧
      (∀ a x, x ∈ V → U a x ∈ V) ∧
      ∃ x ∈ X, dimH {z ∈ X | z - x ∈ V} = finrank ℝ V) := by
  exact SimilarityDimension.hochman_1_3 r U b hr hc hf X hk hn hx s hs ht

theorem existence_of_similarity_dimension
    {A : Type*} [Fintype A] [Nonempty A] (r : A → ℝ)
    (hp : ∀ a, 0 < r a) (hr : ∀ a, r a < 1) :
    ∃! s : ℝ, 0 ≤ s ∧ ∑ a, r a ^ s = 1 :=
  SimilarityDimension.similarity_exponent r hp hr

theorem invariant_slice_bounds
    {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : A → ℝ) (hp : ∀ a, 0 < p a) (ht : ∑ a, p a = 1)
    (r : A → ℝ) (U : A → E ≃ₗᵢ[ℝ] E) (b : A → E)
    (hr : ∀ a, 0 < r a) (hc : ∀ a, r a < 1)
    (hf : ∀ (z : E) (V : Submodule ℝ E),
      (∀ a x, x-z ∈ V → b a + r a • U a x - z ∈ V) → V = ⊤)
    (X : Set E) (hk : IsCompact X) (hn : X.Nonempty)
    (hx : ∀ a, ∀ x ∈ X, b a + r a • U a x ∈ X)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hν : ν = ∑ a, ENNReal.ofReal (p a) • ν.map (fun x => b a + r a • U a x)) :
    let χ := ∑ a, p a * (-Real.log (r a))
    let F (n : ℕ) (w : Fin n → A) (x : E) :=
      (List.ofFn w).foldr (fun a y => b a + r a • U a y) x
    let q (n : ℕ) (w : Fin n → A) := ∏ i, p (w i)
    let H (V : Submodule ℝ E) (n : ℕ) :=
      -∑ w : Fin n → A, q n w *
        Real.log (∑ v ∈ univ.filter (fun v : Fin n → A => ∀ x, F n v x - F n w x ∈ V), q n v)
    let inv (V : Submodule ℝ E) := ∀ a x, x ∈ V → U a x ∈ V
    let rate (V : Submodule ℝ E) (h : ℝ) := Tendsto (fun n : ℕ => H V n / n) atTop (𝓝 h)
    ∃ d : ℝ, IsLeast {u : ℝ | ∃ (V : Submodule ℝ E) (h : ℝ), inv V ∧ rate V h ∧
        u = Module.finrank ℝ V + h/χ} d ∧
    ∀ V : Submodule ℝ E, inv V → ∃ h : ℝ, rate V h ∧
      ∀ᵐ x ∂ν, x ∈ X ∧
        ENNReal.ofReal (d - h/χ) ≤ dimH {z ∈ X | z - x ∈ V} ∧
        dimH {z ∈ X | z - x ∈ V} ≤ Module.finrank ℝ V ∧
        (d = Module.finrank ℝ V + h/χ →
          dimH {z ∈ X | z - x ∈ V} = Module.finrank ℝ V) := by
  exact SimilarityDimension.slice_formula_explicit p hp ht r U b hr hc hf X hk hn hx ν hν

#print axioms hochman_conjecture_1_3
#print axioms existence_of_similarity_dimension
#print axioms invariant_slice_bounds

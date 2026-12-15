import CriticalSlices

/-!
Principal ideal of critical projection directions.
J Y means that countably many sets of strictly smaller dimension cover
the part of X omitted by Y. Only the maximal space V is assumed invariant
in the conclusion, never the tested W.

After building CriticalSlices:
  lake env lean -t0 -DwarningAsError=true papers/critical-slices/Statement.lean
-/
open Module MeasureTheory Finset
open scoped Classical

theorem principal_ideal_of_projections
    {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (r : A → ℝ) (U : A → E ≃ₗᵢ[ℝ] E) (b : A → E)
    (hr : ∀ a, 0 < r a) (hc : ∀ a, r a < 1)
    (hf : ∀ (z : E) (V : Submodule ℝ E),
      (∀ a x, x-z ∈ V → b a + r a • U a x - z ∈ V) → V = ⊤)
    (X : Set E) (hk : IsCompact X) (hn : X.Nonempty)
    (hx : X = ⋃ a, (fun x => b a + r a • U a x) '' X)
    (s : ℝ) (ht : ∑ a, r a ^ s = 1)
    (hdrop : dimH X < min (finrank ℝ E : ENNReal) (ENNReal.ofReal s))
    (hfree : ∀ n : ℕ, Function.Injective (fun w : Fin n → A =>
      fun x : E => (List.ofFn w).foldr (fun a y => b a + r a • U a y) x)) :
    ∃ V : Submodule ℝ E, 0 < finrank ℝ V ∧ finrank ℝ V < finrank ℝ E ∧
      (∀ a x, x ∈ V → U a x ∈ V) ∧
      let J := fun Y : Set E => ∃ Z : ℕ → Set E,
        (∀ i, dimH (Z i) < dimH X) ∧ X ⊆ Y ∪ ⋃ i, Z i
      let G := {x ∈ X | dimH {z ∈ X | z-x ∈ V} = finrank ℝ V}
      (∃ ε : ℝ, 0 < ε ∧ ∀ W : Submodule ℝ E, ¬ W ≤ V → ∀ Y, J Y →
          dimH X + ENNReal.ofReal ε ≤ dimH (Wᗮ.starProjection '' Y) + finrank ℝ W) ∧
      (∃ Y ⊆ X, J Y ∧ G ⊆ Y ∧ dimH Y = dimH X ∧
        ∀ W ≤ V, dimH (Wᗮ.starProjection '' Y) + finrank ℝ W = dimH X) ∧
      (∃ F ⊆ G, IsCompact F ∧ dimH F = dimH X ∧
        (dimH (Vᗮ.starProjection '' F) + finrank ℝ V = dimH X) ∧
        ∀ x ∈ F, dimH {z ∈ F | z-x ∈ V} = finrank ℝ V) :=
  FixedSlices.critical_slices r U b hr hc hf X hk hn hx s ht hdrop hfree

#print axioms principal_ideal_of_projections

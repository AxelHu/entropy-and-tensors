import FixedSlices

/-!
The stronger possibility raised immediately after Conjecture 1.3 in
Hochman, arXiv:1503.09043, p. 6. A single invariant V works. The set of
good points G and even a compact all-fibres witness F have full dimension.

Run after building FixedSlices:
  lake env lean -t0 -DwarningAsError=true papers/fixed-slices/Statement.lean
-/
open Module MeasureTheory Finset
open scoped Classical

theorem hochman_full_dimensional_form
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
      let G := {x ∈ X | dimH {z ∈ X | z-x ∈ V} = finrank ℝ V}
      dimH G = dimH X ∧ (dimH (Vᗮ.starProjection '' G) + finrank ℝ V = dimH X) ∧
      ∃ F : Set E, F ⊆ G ∧ IsCompact F ∧ dimH F = dimH X ∧
        (dimH (Vᗮ.starProjection '' F) + finrank ℝ V = dimH X) ∧
        ∀ x ∈ F, dimH {z ∈ F | z-x ∈ V} = finrank ℝ V) :=
  FixedSlices.fixed_slices r U b hr hc hf X hk hn hx s hs ht

#print axioms hochman_full_dimensional_form

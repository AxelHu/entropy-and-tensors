import VertexPairs

/-! The two bounds in Mathlib notation. The map σ is arbitrary, hence in
particular it may be the fixed-point-free involution encoding an optimal
perfect matching; the sum with σ counts each matching edge twice. -/
open Module
namespace CheckVertexPairs
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem all_dimensions {d : ℕ} (hd : 2 ≤ d) (hf : finrank ℝ E = d) :
    ∃ P : Fin (40*(d+1)^2) → E, Function.Injective P ∧
      ∀ c (σ : Fin (40*(d+1)^2) → Fin (40*(d+1)^2)),
      ((d:ℝ)+1/6000) * (∑ i, dist (P i) (P (σ i))) <
        ((d:ℝ)+1) * (∑ i, dist (P i) (P c)) :=
  VertexPairs.counterexample E hd hf

theorem plane (hf : finrank ℝ E = 2) :
    ∃ P : Fin 54 → E, Function.Injective P ∧
      ∀ c (σ : Fin 54 → Fin 54),
      (1334639/1000000:ℝ) * (∑ i, dist (P i) (P (σ i))) <
         2 * (∑ i, dist (P i) (P c)) :=
  VertexPairs.Triangle.planar E hf

theorem priced :
    ∃ P : Fin 138 → EuclideanSpace ℝ (Fin 2), Function.Injective P ∧
      ∀ c (σ : Equiv.Perm (Fin 138)), (133507/100000:ℝ) *
        (∑ i, dist (P i) (P (σ i))) < 2 * (∑ i, dist (P i) (P c)) :=
  VertexPairs.Table.priced

#print axioms priced
#print axioms all_dimensions
#print axioms plane
end CheckVertexPairs

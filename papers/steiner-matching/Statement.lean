import SteinerMatching

/-! A standalone statement using only mathlib notions.
The expressions use twice the length of a matching: one term per label.
No part of the proof imports this file. -/

open Module
namespace EuclideanMatching

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The bound holds for every finite even list, including repeated points. -/
theorem upper (x : ι → E) (hd : 3 ≤ finrank ℝ E) (he : Even (Fintype.card ι)) :
    ∃ (y : E) (σ : ι → ι), Function.Involutive σ ∧ (∀ i, i ≠ σ i) ∧
      2*(∑ i, dist (x i) y) ≤ Real.sqrt (2*(finrank ℝ E : ℝ)/(finrank ℝ E+1)) *
        ∑ i, dist (x i) (x (σ i)) := by
  obtain ⟨y,σ,h⟩ := SteinerMatching.steiner_matching x hd he
  exact ⟨y,σ.mate,σ.invol,σ.ne,h⟩

/-- A single nonzero distance and multiplicity k/(d+1) at each of the sites. -/
theorem equality (x : ι → E) (hd : 3 ≤ finrank ℝ E) (he : Even (Fintype.card ι))
    (h : ∃ i j, x i ≠ x j) :
    (∀ y : E, ∀ σ : ι → ι, Function.Involutive σ → (∀ i, i ≠ σ i) →
      Real.sqrt (2*(finrank ℝ E : ℝ)/(finrank ℝ E+1)) * (∑ i, dist (x i) (x (σ i))) ≤
        2*(∑ i, dist (x i) y)) ↔
    ∃ r : ℝ, 0 < r ∧ (∀ i j, x i ≠ x j → dist (x i) (x j)=2*r) ∧
      ∀ i, Nat.card {j // x j=x i} * (finrank ℝ E+1) = Fintype.card ι := by
  refine Iff.trans ?_ (SteinerMatching.equality x hd he h)
  exact ⟨fun u y σ => u y σ.mate σ.invol σ.ne,fun u y σ hi hn => u y ⟨σ,hi,hn⟩⟩

/-- Any smaller constant fails for 2(d+1) distinct points, even for arbitrary maps. -/
theorem sharp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 3 ≤ finrank ℝ E) (c : ℝ)
    (hc : c < Real.sqrt (2*(finrank ℝ E : ℝ)/(finrank ℝ E+1))) :
    ∃ x : Fin (finrank ℝ E+1) × Bool → E, Function.Injective x ∧
      ∀ y : E, ∀ σ : Fin (finrank ℝ E+1) × Bool → Fin (finrank ℝ E+1) × Bool,
        c*(∑ i, dist (x i) (x (σ i))) < 2*(∑ i, dist (x i) y) :=
  SteinerMatching.factor_sharp E hd c hc

#print axioms upper
#print axioms equality
#print axioms sharp
end EuclideanMatching

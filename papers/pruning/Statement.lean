import Pruning

/-!
Four finite statements using only Mathlib terminology. In the first three,
D j is a list of observations (the successive output digits). The predicate
fits says that there are at most cap possible next digits given any prefix.
Later input caps b are allowed to use the previous output caps k.
-/

namespace SimultaneousThinning
open Finset

variable {I X J : Type} [Fintype I] [Fintype X] [DecidableEq I]

/-- A non-normalized unbiased random restriction, with a bound for every
marked point x and every event S, all for the same random restriction. -/
theorem marked
    (U : List J) (D : J → List (X → I)) (b k : J → ℕ) (a : J → ℝ)
    (hA : ∀ j, 0 < a j ∧ a j < 1) (hc : ∀ j, (b j : ℝ)^(a j) ≤ k j)
    (μ : X → ℝ) (hp : ∀ x, 0 ≤ μ x) :
    let fits := fun (cap : ℕ) (digits : List (X → I)) (v : X → ℝ) =>
      ∀ pre d tail, digits = pre ++ d::tail → ∀ S : Finset X,
        (∀ x ∈ S, 0 < v x) →
        (∀ x ∈ S, ∀ y ∈ S, ∀ f ∈ pre, f x = f y) → #(S.image d) ≤ cap
    (∀ l j r, U = l ++ j::r → ∀ ν : X → ℝ,
      (∀ x, 0 ≤ ν x ∧ (μ x = 0 → ν x = 0)) →
      (∀ i ∈ l, fits (k i) (D i) ν) → fits (b j) (D j) ν) →
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (v : Ω → X → ℝ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, (∀ x, 0 ≤ v i x ∧ (μ x = 0 → v i x = 0)) ∧
         ∀ j ∈ U, fits (k j) (D j) (v i)) ∧
      (∀ x, ∑ i, p i * v i x = μ x) ∧
      (∀ x (S : Finset X),
        (U.map a).prod * ∑ i, p i * (v i x * ∑ y ∈ S, v i y)
          ≤ μ x * ((∑ y, μ y)^(1 - (U.map a).prod) * (∑ y ∈ S, μ y)^(U.map a).prod)) := by
  intro _ h
  exact Pruning.family U D b k a hA hc μ hp h

/-- A probability measure realizing an arbitrary nonnegative test budget. -/
theorem transfer {T : Type} [Fintype T]
    (U : List J) (D : J → List (X → I)) (b k : J → ℕ) (a : J → ℝ)
    (hA : ∀ j, 0 < a j ∧ a j < 1) (hc : ∀ j, (b j : ℝ)^(a j) ≤ k j)
    (μ : X → ℝ) (hp : ∀ x, 0 ≤ μ x) (hu : ∑ x, μ x = 1)
    (w : X → T → ℝ) (hw : ∀ x i, 0 ≤ w x i) (Y : X → T → Finset X) :
    let fits := fun (cap : ℕ) (digits : List (X → I)) (v : X → ℝ) =>
      ∀ pre d tail, digits = pre ++ d::tail → ∀ S : Finset X,
        (∀ x ∈ S, 0 < v x) →
        (∀ x ∈ S, ∀ y ∈ S, ∀ f ∈ pre, f x = f y) → #(S.image d) ≤ cap
    (∀ l j r, U = l ++ j::r → ∀ ν : X → ℝ,
      (∀ x, 0 ≤ ν x ∧ (μ x = 0 → ν x = 0)) →
      (∀ i ∈ l, fits (k i) (D i) ν) → fits (b j) (D j) ν) →
    ∃ ν : X → ℝ, (∀ x, 0 ≤ ν x ∧ (μ x = 0 → ν x = 0)) ∧ ∑ x, ν x = 1 ∧
      (∀ j ∈ U, fits (k j) (D j) ν) ∧
      (U.map a).prod * ∑ x, ∑ i, w x i * (ν x * ∑ y ∈ Y x i, ν y)
        ≤ ∑ x, ∑ i, w x i * (μ x * (∑ y ∈ Y x i, μ y)^(U.map a).prod) := by
  intro _ h
  exact Pruning.finite_energy U D b k a hA hc μ hp hu h w hw Y

/-- Sharp in the limiting resolution: the dimensions lost in reciprocal
coordinates add. The same law gives a bound at every integer time. -/
theorem reciprocal [Fintype J]
    (D : J → List (X → I)) (b : J → ℕ) (B : J → ℝ) (K : ℕ) (q : ℝ)
    (hk : 0 < (K : ℝ)) (hb : ∀ j, 1 ≤ B j) (hK : ∀ j, (b j : ℝ) ≤ K * B j)
    (hq : q = 2 * Fintype.card J / K) (h0 : 0 < q) (hc : q + q ≤ 1)
    (μ : X → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1) :
    let fits := fun (cap : ℕ) (digits : List (X → I)) (v : X → ℝ) =>
      ∀ pre d tail, digits = pre ++ d::tail → ∀ S : Finset X,
        (∀ x ∈ S, 0 < v x) →
        (∀ x ∈ S, ∀ y ∈ S, ∀ f ∈ pre, f x = f y) → #(S.image d) ≤ cap
    (∀ j, fits (b j) (D j) μ) →
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (v : Ω → X → ℝ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, (∀ x, 0 ≤ v i x ∧ (μ x = 0 → v i x = 0)) ∧ ∀ j, fits (2*K) (D j) (v i)) ∧
      (∀ x, ∑ i, p i * v i x = μ x) ∧
      (∀ x (s : Finset X) (t : ℕ), ∑ i, p i * (v i x * (∑ y ∈ s, v i y))
        ≤ μ x * ((∏ j, B j)^t * (∑ y ∈ s, μ y) + q^t)) ∧
      (∀ a : ℝ, 0 < a → q ≤ (q / ∏ j, B j)^a →
        ∀ x (s : Finset X), q * ∑ i, p i * (v i x * (∑ y ∈ s, v i y)) ≤ 2 * μ x * (∑ y ∈ s, μ y)^a) := by
  intro _ hw
  exact Pruning.harmonic D b B K q hk hb hK hq h0 hc μ hp hm hw

#print axioms reciprocal

/-- A test family on a finite alphabet can be met only sparsely by
a suitable labelling, under the explicit integer budget below. -/
theorem labels {V : Type} [Fintype V] [DecidableEq V]
    (k B : ℕ) (F : Finset (Finset V)) (hB : ∀ A ∈ F, #A ≤ B)
    (h : #F * (Fintype.card V + B)^Fintype.card X <
      2^k * (Fintype.card V)^Fintype.card X) :
    ∃ g : X → V, ∀ A ∈ F, #{x | g x ∈ A} < k :=
  Pruning.sparse k B F hB h

#print axioms labels
#print axioms marked
#print axioms transfer

end SimultaneousThinning

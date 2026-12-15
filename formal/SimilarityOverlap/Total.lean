import SimilarityOverlap.Candidates

/-! Total entropy on the final labels, allowing skipped steps and exceptional schedules. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

namespace Band

variable {Ω K Z U : Type*} [Fintype Ω] [Fintype U]

lemma partition (T : Tree Ω K) (S : Finset ℕ) {N : ℕ} (h : S ⊆ range N) :
    T.μ.H (T.key N) = T.μ.H (T.key 0) + answerEntropy T (range N \ S) +
        answerEntropy T S := by
  rw [answerEntropy,answerEntropy,add_assoc,sum_sdiff h,sum_range_sub (fun i => T.μ.H (T.key i))]
  ring

/-- Each schedule may have a different set of tested levels. Only
lists of controlled cardinality in one parent need to be tested.
The complementary entropy is left unchanged. -/
theorem total (B : Band) (ν : Law U) (T : U → Tree Ω K) (S : U → Finset ℕ)
    (R : U → ℕ → ℕ → Ω → Ω → Prop) (O : U → Ω → Z) (N : U → ℕ)
    (h : ∀ g, ∀ i ∈ S g, ∀ k ∈ B.levels, ∀ x,
      (T g).ListTests (O g) (R g i (B.a*k)) B.t i (B.a*k) x)
    (hn : ∀ g, ∀ i ∈ S g, i + B.a * B.hi ≤ N g)
    {A : ℝ} (ha : 1 ≤ A) (hb : ∀ g, (T g).b * Real.exp (-A/2) ≤ B.t)
    {E s : ℝ} (he : 0 ≤ E) (hs : 0 < s)
    (hp : ∀ k ∈ B.levels, (mean ν fun g => B.pairs (T g) (S g) (R g) k) ≤
      E * Real.exp (-((32*B.t*B.a + 2*s)*k))) :
    (mean ν fun g => (T g).μ.H ((T g).key (N g))) ≤
      (mean ν fun g =>
        (T g).μ.H ((T g).key 0) + answerEntropy (T g) (range (N g) \ S g) +
        (B.priceFactor * (CE (T g).μ ((T g).key 0) (O g) - CE (T g).μ ((T g).key (N g)) (O g)) +
        B.runningFactor A (T g).b * mean (T g).μ ((T g).runCost 0 (N g)) +
        (S g).card * B.tiny (T g).b)) +
      (E * B.δ / s) / (1 - Real.exp (-s)) := by
  have htest : ∀ g, B.Provides (T g) (S g) (R g) (O g) :=
    fun g i hi x hx => (T g).tests_of_lists (h g i hi _ hx x)
  have hp' : 0 < B.a * B.hi := Nat.mul_pos B.a_pos
    ((show 0 < B.lo by have := B.floor; omega).trans_le B.order)
  have sub (g : U) : S g ⊆ range (N g) :=
    fun i hi => mem_range.mpr (by have := hn g i hi; omega)
  have hd := B.averagedCharge ν T S R O N htest hn ha hb he hs hp
  have eq (g : U) := partition (T g) _ (sub g)
  simp_rw [eq]
  rw [mean_add,mean_add ν (fun g => (T g).μ.H ((T g).key 0) +
    answerEntropy (T g) (range (N g) \ S g)) (fun g =>
      B.priceFactor * (CE (T g).μ ((T g).key 0) (O g) - CE (T g).μ ((T g).key (N g)) (O g)) +
      B.runningFactor A (T g).b * mean (T g).μ ((T g).runCost 0 (N g)) +
      (S g).card * B.tiny (T g).b)]
  linarith

end Band

end SimilarityOverlap

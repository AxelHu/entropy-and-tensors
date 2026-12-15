import SimilarityOverlap.PairBudget

/-! An explicit test-to-entropy inequality on an arbitrary set of steps. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

namespace Band
variable {Ω K Z : Type*} [Fintype Ω] (B : Band) (T : Tree Ω K) (S : Finset ℕ)
    (R : ℕ → ℕ → Ω → Ω → Prop)

def priceFactor := 6 * B.t / B.u

def runningFactor (A : ℝ) (b : ℕ) :=
  32 * (5*B.t+2*A) * A / B.t + b * A / (1-Real.exp (-B.u)) +
    Real.exp (B.δ*B.lo)

def tiny (b : ℕ) := B.δ*B.hi * Real.exp (-(B.δ*B.hi)) * b

def answerEntropy (T : Tree Ω K) (S : Finset ℕ) :=
  ∑ i ∈ S, (T.μ.H (T.key (i+1)) - T.μ.H (T.key i))

/-- All step entropies on the chosen set, not just the surprises for
which tests were supplied. The running term is the expected total
number of disagreements with an independent conditional redraw. -/
theorem finiteCharge {O : Ω → Z} (h : B.Provides T S R O)
    {N : ℕ} (hn : ∀ i ∈ S, i + B.a * B.hi ≤ N)
    {A : ℝ} (ha : 1 ≤ A) (hb : T.b * Real.exp (-A/2) ≤ B.t) :
    answerEntropy T S ≤
      B.priceFactor * (CE T.μ (T.key 0) O - CE T.μ (T.key N) O) +
      B.runningFactor A T.b * mean T.μ (T.runCost 0 N) +
      S.card * B.tiny T.b +
      ∑ k ∈ B.levels, B.coefficient k * B.pairs T S R k := by
  have hpos : 0 < B.a * B.hi := Nat.mul_pos B.a_pos
    ((show 0 < B.lo by have := B.floor; omega).trans_le B.order)
  have hsub : S ⊆ range N := fun i hi =>
    mem_range.mpr (by have := hn i hi; omega)
  rw [answerEntropy]
  simp_rw [←T.mean_J]
  refine (B.discard_bound T S R hsub).trans ?_
  have hd := Schedule.charge (B.valid T S R h hn ha hb)
  have hh := B.sum_bound T S R hsub
  unfold priceFactor runningFactor tiny
  linear_combination hd + hh


end Band

end SimilarityOverlap

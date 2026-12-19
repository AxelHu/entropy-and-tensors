import PrefixColours
open MeasureTheory Finset

namespace PrefixColourExpectationTests
theorem randomized {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Ω→ℕ×ℕ→α)
    (p : ∀ᵐ ω ∂μ, PrefixColours.separate (C ω)) (r : ℝ) (hr : r<Real.sqrt 2) (N : ℕ)
    (h : ∀ n, Measurable (fun ω =>
      ((((Ico 1 (n+1)) ×ˢ (Ico 1 (n+1))).filter (fun e => e.1≠e.2)).image (C ω)).card : Ω→ℝ)) :
    ∃ n≥N, r*n < ∫ ω,
      (((((Ico 1 (n+1)) ×ˢ (Ico 1 (n+1))).filter (fun e => e.1≠e.2)).image (C ω)).card : ℝ) ∂μ :=
  PrefixColours.Expectation.random_arbitrarily_large μ C p h r hr N
end PrefixColourExpectationTests

open Filter Topology
open scoped Topology
namespace PrefixColourExpectationTests
theorem stable_ratio {α : Type*} [DecidableEq α]
    (C : ℕ×ℕ→α) (p : PrefixColours.separate C) (c : ℝ)
    (h : ∀ᶠ n : ℕ in atTop,
      (((((Ico 1 (n+1)) ×ˢ (Ico 1 (n+1))).filter (fun e => e.1≠e.2)).image C).card : ℝ)
      ≤ Real.sqrt 2*n+c) :
    Tendsto (fun n : ℕ =>
      (((((Ico 1 (n+1)) ×ˢ (Ico 1 (n+1))).filter (fun e => e.1≠e.2)).image C).card : ℝ)/n)
      atTop (𝓝 (Real.sqrt 2)) := PrefixColours.Stability.stability_ratio_eventual p h
end PrefixColourExpectationTests

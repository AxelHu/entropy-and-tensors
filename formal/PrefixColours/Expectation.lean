import PrefixColours.Budget
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! Expectation does not improve the sharp prefix cost. No martingale,
independence between rows, or assumption on a choice made at each
arrival is needed. The witnessing stopping size is deterministic. -/

noncomputable section
open Finset MeasureTheory Filter

namespace PrefixColours.Expectation

variable {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]

def randomCost (C : Ω → ℕ×ℕ→α) (n : ℕ) (ω : Ω) : ℝ :=
  ((symbols (C ω) n).card:ℝ)

def expectedCost (μ : Measure Ω) (C : Ω→ℕ×ℕ→α) (n : ℕ) : ℝ :=
  ∫ ω, randomCost C n ω ∂μ

/-- The exact finite budget holds in expectation for any law of proper
arrays, with the off-diagonal counts taken inside the expectation. -/
theorem expected_budget (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Ω→ℕ×ℕ→α)
    (proper : ∀ᵐ ω ∂μ, separate (C ω)) (hint : ∀ n, Integrable (randomCost C n) μ)
    (N : ℕ) :
    Real.sqrt 2*harmonic N-2 ≤ expectedCost μ C N*(1/((N:ℝ)+1)) +
      ∑ n ∈ pts N, expectedCost μ C n*g n := by
  have f (n : ℕ) : Integrable (fun ω => randomCost C n ω * g n) μ := (hint n).mul_const _
  have a : Integrable (fun ω => randomCost C N ω * (1/((N:ℝ)+1))) μ := (hint N).mul_const _
  have b : Integrable (fun ω => ∑ n ∈ pts N, randomCost C n ω*g n) μ :=
    integrable_finset_sum _ (fun n _ => f n)
  have h := integral_mono_ae (integrable_const (Real.sqrt 2*harmonic N-2)) (a.add b)
    (proper.mono fun ω hp => prefix_budget hp N)
  change (∫ _ : Ω, Real.sqrt 2*harmonic N-2 ∂μ) ≤
    (∫ ω, randomCost C N ω * (1/((N:ℝ)+1)) + ∑ n ∈ pts N, randomCost C n ω*g n ∂μ) at h
  rw [integral_const,probReal_univ,one_smul,integral_add a b,
      integral_mul_const,integral_finset_sum _ (fun n _ => f n)] at h
  simp_rw [integral_mul_const] at h
  exact h

omit [MeasurableSpace Ω] [DecidableEq α] in
private theorem real_cost_ceiling {z : ℕ→ℝ} {r c : ℝ} (hr : 0≤r) (hc : 0≤c)
    (h : ∀ n,z n≤r*n+c) (N : ℕ) :
    z N*(1/((N:ℝ)+1))+(∑ n ∈ pts N, z n*g n) ≤ r*harmonic N+r+2*c := by
  have hu : z N * (1 / ((N:ℝ)+1)) ≤ r+c := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    nlinarith [h N,mul_nonneg hc (show (0:ℝ)≤N by positivity)]
  have hv : ∑ n ∈ pts N, z n*g n ≤
      ∑ n ∈ pts N, (r*(1/((n:ℝ)+1))+c*g n) := by
    apply sum_le_sum
    intro n hn
    have hp : 0<n := (mem_Ico.mp hn).1
    have e : (n:ℝ)*g n=1/((n:ℝ)+1) := by unfold g; field_simp
    rw [←e]
    linarith [mul_le_mul_of_nonneg_right (h n) (g_pos hp).le]
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hv
  unfold harmonic
  linarith [mul_le_mul_of_nonneg_left (pts_g N) hc]

/-- At arbitrarily late deterministic sizes the expected palette cost
exceeds any proposed slope r < sqrt 2. It is not a sample-dependent choice. -/
theorem expected_arbitrarily_large (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Ω→ℕ×ℕ→α) (proper : ∀ᵐ ω ∂μ, separate (C ω))
    (hint : ∀ n, Integrable (randomCost C n) μ) (r : ℝ) (hr : r<Real.sqrt 2) (N : ℕ) :
    ∃ n≥N, r*n<expectedCost μ C n := by
  have epos (n : ℕ) : 0≤expectedCost μ C n :=
    integral_nonneg fun _ => Nat.cast_nonneg _
  have em : Monotone (expectedCost μ C) := by
    intro n m h
    exact integral_mono (hint n) (hint m) fun ω => by
      change ((symbols (C ω) n).card:ℝ)≤((symbols (C ω) m).card:ℝ)
      exact_mod_cast Finset.card_le_card (symbols_mono _ h)
  by_contra! bad
  have rp : 0≤r := nonneg_of_mul_nonneg_left
    ((epos (N+1)).trans (bad (N+1) (by omega))) (by positivity)
  let c := expectedCost μ C N
  have hc : 0≤c := epos N
  have hh (n : ℕ) : expectedCost μ C n≤r*n+c := by
    rcases le_total N n with h|h
    · exact (bad n h).trans (le_add_of_nonneg_right hc)
    · exact (em h).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨M,hM⟩ := harmonic_big ((r+2*c+2)/(Real.sqrt 2-r))
  rw [div_lt_iff₀ (by linarith : 0<Real.sqrt 2-r)] at hM
  linarith [expected_budget μ C proper hint M,real_cost_ceiling rp hc hh M]


/-- For a measurable random palette cost the integrability hypothesis is
automatic: a deterministic prefix has only finitely many cells. -/
theorem randomCost_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (C : Ω→ℕ×ℕ→α)
    (n : ℕ) (h : Measurable (randomCost C n)) : Integrable (randomCost C n) μ := by
  apply Integrable.of_bound h.aestronglyMeasurable ((square n).card:ℝ)
  filter_upwards with ω
  unfold randomCost
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Finset.card_image_le (s:=square n) (f:=C ω))

/-- No randomized strategy with measurable costs can beat the √2 prefix
lower bound in expectation on all sufficiently late deterministic sizes. -/
theorem random_arbitrarily_large (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Ω→ℕ×ℕ→α) (proper : ∀ᵐ ω ∂μ, separate (C ω))
    (hm : ∀ n, Measurable (randomCost C n)) (r : ℝ) (hr : r<Real.sqrt 2) (N : ℕ) :
    ∃ n≥N, r*n<expectedCost μ C n :=
  expected_arbitrarily_large μ C proper (fun n => randomCost_integrable μ C n (hm n)) r hr N

end PrefixColours.Expectation

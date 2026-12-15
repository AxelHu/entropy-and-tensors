import SimilarityDimension.EntropyMinimum
import DiagonalDimension.Uniqueness

/-! Infinite Bernoulli coding, using the prefix and cylinder calculus of DiagonalDimension. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Metric MeasureTheory Filter Topology

variable (ω : ℕ → A)

omit [FiniteDimensional ℝ E] in
lemma later_bound (h : n ≤ m) :
    ‖D.B (initial m ω) - D.B (initial n ω)‖ ≤ D.L (initial n ω) * D.radius := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [initial_cat]
  exact D.B_close _

omit [FiniteDimensional ℝ E] in
lemma shrink (x : W A n) : D.L x ≤ (Real.exp (-D.low))^n := by
  rw [←Real.exp_nat_mul,←D.exp_neg_ell,mul_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg (D.low_le x))

omit [FiniteDimensional ℝ E] in
lemma shrink_zero : Tendsto (fun n : ℕ => (Real.exp (-D.low))^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr D.low_pos))

lemma code_exists : ∃ z, Tendsto (fun n => D.B (initial n ω)) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_tendsto_0' (fun n : ℕ => (Real.exp (-D.low))^n * D.radius)
  · intro n m he
    rw [dist_comm,dist_eq_norm]
    exact (D.later_bound ω he).trans
      (mul_le_mul_of_nonneg_right (D.shrink _) (Nat.cast_nonneg _))
  simpa using D.shrink_zero.mul_const (D.radius:ℝ)

def code := (D.code_exists ω).choose

theorem code_limit : Tendsto (fun n => D.B (initial n ω)) atTop (𝓝 (D.code ω)) :=
  (D.code_exists ω).choose_spec

lemma code_tube (n : ℕ) :
    ‖D.code ω - D.B (initial n ω)‖ ≤ D.L (initial n ω) * D.radius := by
  apply le_of_tendsto ((D.code_limit ω).sub_const _).norm
  exact (eventually_ge_atTop n).mono fun m hm => D.later_bound ω hm

variable [MeasurableSpace E] [BorelSpace E]

lemma code_meas [MeasurableSpace A] [MeasurableSingletonClass A] :
    Measurable D.code := by
  refine measurable_of_tendsto_metrizable (f:=fun n ω => D.B (initial n ω))
    (fun n => (measurable_of_finite D.B).comp (initial_meas n)) ?_
  exact tendsto_pi_nhds.mpr (fun z => D.code_limit z)

def measure : Measure E :=
  letI : MeasurableSpace A := ⊤
  (DiagonalDimension.letters D.μ).map D.code

instance measure_prob : IsProbabilityMeasure D.measure := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  exact Measure.isProbabilityMeasure_map D.code_meas.aemeasurable


end SIFS

end SimilarityDimension

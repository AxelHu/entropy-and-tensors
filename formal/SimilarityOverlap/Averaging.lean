import SimilarityOverlap.FiniteCharge

/-! Average before paying for the close-pair exceptions, so that fresh comparisons can be used. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

namespace Band

variable (B : Band)

lemma decay_sum {E s : ℝ} (he : 0 ≤ E) (hs : 0 < s) {P : ℕ → ℝ}
    (hp : ∀ k ∈ B.levels, P k ≤ E * Real.exp (-((32*B.t*B.a + 2*s)*k))) :
    ∑ k ∈ B.levels, B.coefficient k * P k ≤
      (E * B.δ / s) / (1 - Real.exp (-s)) := by
  have hδ := B.base
  have h1 : (∑ k ∈ B.levels, B.coefficient k * P k) ≤
      ∑ k ∈ B.levels, (E * B.δ / s) * Real.exp (-s)^k := by
    refine sum_le_sum fun k hk => (mul_le_mul_of_nonneg_left (hp k hk)
      (B.coefficient_nn _)).trans ?_
    rw [coefficient,Nat.cast_mul,mul_mul_mul_comm,←Real.exp_add,
      show 32*B.t*(B.a*k : ℝ) + -((32*B.t*B.a + 2*s)*k) = -(s*k) + k*(-s) by ring,
      Real.exp_add,Real.exp_nat_mul,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ hs,Real.exp_neg]
    have hv := mul_le_mul_of_nonneg_right
      (show s*k ≤ Real.exp (s*k) by linarith [Real.add_one_le_exp (s*k)])
      (show 0 ≤ E*B.δ*(Real.exp (s*k))⁻¹ by positivity)
    convert hv using 1
    · ring
    · rw [←mul_assoc, mul_comm (Real.exp _), mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne',mul_one]
  have h2 : (∑ k ∈ B.levels, Real.exp (-s)^k) * (1 - Real.exp (-s)) ≤ 1 := by
    have hh := geom_sum_Ico_mul (Real.exp (-s)) (show 0 ≤ B.hi+1 by omega)
    have hn : B.levels ⊆ Ico 0 (B.hi+1) :=
      fun k hk => mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_of_le (mem_Icc.mp hk).2⟩
    refine (mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => by positivity)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))).trans ?_
    rw [pow_zero] at hh
    linarith [show 0 ≤ Real.exp (-s)^(B.hi+1) by positivity]
  rw [←mul_sum] at h1
  refine h1.trans ?_
  rw [le_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))),mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h2

variable {Ω K Z U : Type*} [Fintype Ω] [Fintype U]

theorem averagedCharge (ν : Law U) (T : U → Tree Ω K) (S : U → Finset ℕ)
    (R : U → ℕ → ℕ → Ω → Ω → Prop) (O : U → Ω → Z) (N : U → ℕ)
    (h : ∀ g, B.Provides (T g) (S g) (R g) (O g))
    (hn : ∀ g, ∀ i ∈ S g, i + B.a * B.hi ≤ N g)
    {A : ℝ} (ha : 1 ≤ A) (hb : ∀ g, (T g).b * Real.exp (-A/2) ≤ B.t)
    {E s : ℝ} (he : 0 ≤ E) (hs : 0 < s)
    (hp : ∀ k ∈ B.levels, (mean ν fun g => B.pairs (T g) (S g) (R g) k) ≤
      E * Real.exp (-((32*B.t*B.a + 2*s)*k))) :
    (mean ν fun g => answerEntropy (T g) (S g)) ≤
      (mean ν fun g =>
        B.priceFactor * (CE (T g).μ ((T g).key 0) (O g) - CE (T g).μ ((T g).key (N g)) (O g)) +
        B.runningFactor A (T g).b * mean (T g).μ ((T g).runCost 0 (N g)) +
        (S g).card * B.tiny (T g).b) +
      (E * B.δ / s) / (1 - Real.exp (-s)) := by
  refine (mean_mono ν fun g => B.finiteCharge _ _ _ (h g) (hn g) ha (hb g)).trans ?_
  rw [mean_add,mean_sum]
  simp only [mean_left]
  exact add_le_add_right (B.decay_sum he hs hp) _

end Band

end SimilarityOverlap

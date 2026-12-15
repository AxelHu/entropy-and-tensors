import PlaneDiameter.Atomic

/-! Integrate out one free coordinate at a time in an empirical distance sum. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

open MeasureTheory
open scoped ENNReal

def potential (μ : Measure ℂ) (a : ℂ) := ∫ b, dist a b ∂μ

variable {X : Set ℂ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

lemma dist_int (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) (hm : ∀ᵐ z ∂μ, z ∈ X)
    {x : ℂ} (hx : x ∈ X) : Integrable (fun z => dist x z) μ := by
  apply (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards [hm] with z hz
  rw [Real.norm_of_nonneg dist_nonneg]
  exact h x hx z hz

lemma pot_int (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) (hm : ∀ᵐ z ∂μ, z ∈ X) :
    Integrable (potential μ) μ := by
  have he : StronglyMeasurable (potential μ) :=
    (show Continuous (fun z : ℂ × ℂ => dist z.1 z.2) by fun_prop).stronglyMeasurable.integral_prod_right'
  apply (integrable_const (1:ℝ)).mono' he.aestronglyMeasurable
  filter_upwards [hm] with z hz
  have hh := integral_mono_ae (dist_int h hm hz) (integrable_const (1:ℝ))
    (Filter.Eventually.mono hm (fun x hx => h z hz x hx))
  rw [Real.norm_of_nonneg (show 0≤potential μ z from integral_nonneg fun _ => dist_nonneg)]
  simpa only [integral_const,probReal_univ,one_smul] using hh

def score (μ : Measure ℂ) {n : ℕ} (x : Fin n → ℂ) (m : ℝ) :=
  (∑ i, ∑ j, dist (x i) (x j)) + 2*m*(∑ i, potential μ (x i)) + m*(m-1)*energy μ

lemma next_score (μ : Measure ℂ) {n : ℕ} (x : Fin n → ℂ) (m : ℝ) (a : ℂ) :
    score μ (Fin.cons a x) m =
      score μ x m + 2 * (∑ i, dist (x i) a) + 2*m*potential μ a := by
  simp only [score, Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,dist_self,
    dist_comm a, sum_add_distrib]
  ring

lemma integrate_score (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) (hm : ∀ᵐ z ∂μ, z ∈ X)
    {n : ℕ} {x : Fin n → ℂ} (hx : ∀ i, x i ∈ X) (m : ℝ) {K : ℝ}
    (hk : ∀ z ∈ X, score μ (Fin.cons z x) m ≤ K) : score μ x (m+1) ≤ K := by
  have hi (i : Fin n) (_ : i∈Finset.univ) : Integrable (fun z => dist (x i) z) μ :=
    dist_int h hm (hx i)
  have hs := (integrable_finset_sum Finset.univ hi).const_mul (2:ℝ)
  have ha := integrable_const (μ:=μ) (score μ x m)
  have hb := (pot_int h hm).const_mul (2*m)
  have hl := integral_mono_ae ((ha.add hs).add hb) (integrable_const K)
    (Filter.Eventually.mono hm (fun z hz => (next_score μ x m z).symm.le.trans (hk z hz)))
  erw [integral_add (ha.add hs) hb,integral_add ha hs,integral_const_mul,integral_const_mul,
    integral_finset_sum Finset.univ hi,integral_const,integral_const,probReal_univ,
    one_smul,one_smul] at hl
  unfold score energy potential at *
  linarith

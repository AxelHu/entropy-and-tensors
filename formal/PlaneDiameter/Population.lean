import PlaneDiameter.Empirical

/-! Exact finite-law to Borel-law extension for the expected distance. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

open MeasureTheory
open scoped ENNReal

lemma sample_bound {X : Set ℂ} {M : ℝ} (h : Limit X M) {n : ℕ} (hn : 0<n)
    (x : Fin n → ℂ) (hx : ∀ i, x i ∈ X) (μ : Measure ℂ) :
    score μ x 0 ≤ n^2 * M := by
  let p : Fin n → ℝ := fun _ => 1/n
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : Law p := by
    refine ⟨fun _ => by unfold p; positivity,?_⟩
    simp [p,ht.ne']
  have he : score μ x 0 = n^2 * pair p (dm x) := by
    simp only [score, mul_zero,zero_mul,add_zero,pair,p,dm,mul_sum,Finset.sum_const_zero]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (h p hp x hx) (sq_nonneg _)

lemma all_samples {X : Set ℂ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) (hm : ∀ᵐ z ∂μ, z ∈ X)
    {n : ℕ} (m K : ℝ) (hh : ∀ x : Fin n → ℂ, (∀ i, x i ∈ X) → score μ x m ≤ K) :
    (m+n)*(m+n-1)*energy μ ≤ K := by
  induction n generalizing m with
  | zero =>
    simpa [score] using hh Fin.elim0 (fun i => i.elim0)
  | succ n ih =>
    have step (x : Fin n → ℂ) (hx : ∀ i, x i ∈ X) : score μ x (m+1) ≤ K := by
      apply integrate_score h hm hx
      intro z hz
      apply hh
      intro i
      cases i using Fin.cases with
      | zero => simpa using hz
      | succ j => simpa using hx j
    have hi := ih (m+1) step
    push_cast
    linarith

theorem extend_limit {X : Set ℂ} {M : ℝ} (hX : ∀ x∈X, ∀ y∈X, dist x y ≤ 1)
    (h : Limit X M) : Global X M := by
  intro μ hμ hm
  by_contra! hlt
  have he : 0 ≤ energy μ := integral_nonneg fun _ => integral_nonneg fun _ => dist_nonneg
  obtain ⟨n,hn⟩ := exists_nat_gt (energy μ/(energy μ-M))
  have he' := sub_pos.mpr hlt
  have hn' : (0:ℝ) < n := (div_nonneg he he'.le).trans_lt hn
  have hs := all_samples hX hm 0 (n^2 * M) (n:=n)
    (fun x hx => sample_bound h (by exact_mod_cast hn') x hx μ)
  have hh := (div_lt_iff₀ he').mp hn
  linarith [mul_lt_mul_of_pos_left hh hn']

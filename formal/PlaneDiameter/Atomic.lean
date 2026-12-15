import PlaneDiameter.Stability
import Mathlib.MeasureTheory.Integral.Prod

/-! Pass from Borel laws to finite labelled distributions. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

open MeasureTheory
open scoped ENNReal

def energy (μ : Measure ℂ) := ∫ a, ∫ b, dist a b ∂μ ∂μ

def Global (X : Set ℂ) (M : ℝ) : Prop :=
  ∀ μ : Measure ℂ, IsProbabilityMeasure μ → (∀ᵐ x ∂μ, x∈X) → energy μ ≤ M

def atoms (p : ι → ℝ) (x : ι → ℂ) := ∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i)

lemma atoms_prob {p : ι → ℝ} (hp : Law p) (x : ι → ℂ) :
    IsProbabilityMeasure (atoms p x) := by
  constructor
  simp only [atoms,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,
    measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.pos i),hp.sum,ENNReal.ofReal_one]

lemma atoms_mem {X : Set ℂ} (p : ι → ℝ) {x : ι → ℂ} (h : ∀ i, x i ∈ X) :
    ∀ᵐ z ∂atoms p x, z ∈ X := by
  rw [ae_iff,atoms,Measure.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.smul_apply,Measure.dirac_apply,smul_eq_mul,
    indicator_of_notMem (by exact not_not.mpr (h i)),mul_zero]

lemma atoms_sum {p : ι → ℝ} (hp : Law p) (x : ι → ℂ) (f : ℂ → ℝ) :
    ∫ z, f z ∂atoms p x = ∑ i, p i * f (x i) := by
  have hf (i : ι) : Integrable f (ENNReal.ofReal (p i) • Measure.dirac (x i)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [atoms,integral_finset_sum_measure (fun i _ => hf i)]
  apply sum_congr rfl
  intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp.pos i),smul_eq_mul]

lemma atomic_limit {X : Set ℂ} {M : ℝ} (h : Global X M) : Limit X M := by
  intro I _ p hp x hx
  have hh := h (atoms p x) (atoms_prob hp x) (atoms_mem p hx)
  rw [energy,atoms_sum hp] at hh
  simp only [atoms_sum hp,Finset.mul_sum,←mul_assoc] at hh
  exact hh

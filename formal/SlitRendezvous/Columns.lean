import SlitRendezvous.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Absolute column costs, for signed weights of either sign. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1000000
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]


def weight (q : ι → ℝ) := ∑ i, |q i|

lemma weight_nn (q : ι → ℝ) : 0 ≤ weight q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma weight_eq_zero {q : ι → ℝ} (h : weight q = 0) (i : ι) : q i = 0 := by
  have he : |q i| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (q j))).mp h i (Finset.mem_univ _)
  exact abs_eq_zero.mp he

lemma sum_bounds (M : ι → κ → ℝ) (q : ι → ℝ) (u : ℝ)
    (h : ∀ i, weight (M i) ≤ u) :
    weight (fun j => ∑ i, q i * M i j) ≤ weight q * u := by
  unfold weight at *
  calc
    _ ≤ ∑ j, ∑ i, |q i * M i j| := Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |q i| * (∑ j, |M i j|) := by simp_rw [abs_mul,Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

lemma positivity_cost (a b : ι → ℝ) :
    weight (fun i => a i + b i) ≤ weight a + weight b := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_add_le _ _

lemma weight_integral (m : Measure Ω) [IsFiniteMeasure m] (f : Ω → ι → ℝ)
    (hi : ∀ i, Integrable (fun x => f x i) m)
    {C : ℝ} (h : ∀ x, weight (f x) ≤ C) :
    weight (fun i => ∫ x, f x i ∂m) ≤ m.real univ * C := by
  unfold weight at *
  calc
    _ ≤ ∑ i, ∫ x, |f x i| ∂m := Finset.sum_le_sum fun i _ => abs_integral_le_integral_abs
    _ = ∫ x, ∑ i, |f x i| ∂m := (integral_finset_sum Finset.univ (f:=fun i x => |f x i|) (fun i _ => (hi i).abs)).symm
    _ ≤ ∫ _ : Ω, C ∂m := integral_mono
      (integrable_finset_sum Finset.univ (f:=fun i x => |f x i|) fun i _ => (hi i).abs) (integrable_const _) h
    _ = _ := by rw [integral_const, smul_eq_mul]

lemma weight_scalar (a : ℝ) (v : ι → ℝ) :
    weight (fun i => a*v i) = |a| * weight v := by
  simp [weight, abs_mul, Finset.mul_sum]

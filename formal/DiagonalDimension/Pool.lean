import DiagonalDimension.Sibling
import Mathlib.MeasureTheory.Integral.Average

/-! Pooling nonnegative threshold experiments under one common random shift. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open MeasureTheory

def Paid (f : ℝ → ℝ) (B : ℝ) := (∀ t, 0 ≤ f t) ∧ Integrable f ∧ (∫ t, f t) ≤ B

namespace Paid

variable {J : Type*} {g : ℝ → ℝ} {C : ℝ}

lemma relax (h : Paid g C) {D : ℝ} (he : C ≤ D) : Paid g D := ⟨h.1,h.2.1,h.2.2.trans he⟩

lemma scale (h : Paid g C) {r : ℝ} (hr : 0 ≤ r) : Paid (fun t => r*g t) (r*C) :=
  ⟨fun t => mul_nonneg hr (h.1 t),h.2.1.const_mul _,
    by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left h.2.2 hr⟩

lemma sum (S : Finset J) {f : J → ℝ → ℝ} {B : J → ℝ}
    (h : ∀ j ∈ S, Paid (f j) (B j)) : Paid (fun t => ∑ j ∈ S, f j t) (∑ j ∈ S, B j) := by
  have hi := fun j hj => (h j hj).2.1
  refine ⟨fun t => sum_nonneg fun j hj => (h j hj).1 t,integrable_finset_sum S hi,?_⟩
  rw [integral_finset_sum _ hi]
  exact sum_le_sum fun j hj => (h j hj).2.2

lemma pool [Fintype J] (μ : Law J) {f : J → ℝ → ℝ} {B : J → ℝ}
    (h : ∀ j, Paid (f j) (B j)) : Paid (fun t => mean μ (fun j => f j t)) (mean μ B) :=
  sum univ (f:=fun j t => μ.p j * f j t) (B:=fun j => μ.p j * B j)
    (fun j _ => (h j).scale (μ.nn j))

lemma shift (h : Paid g C) : ∃ t ∈ Set.Icc (0:ℝ) 1, g t ≤ C := by
  obtain ⟨t,ht,he⟩ := exists_le_setAverage (s:=Set.Icc (0:ℝ) 1)
    (by simp) (by simp) h.2.1.integrableOn
  refine ⟨t,ht,he.trans ?_⟩
  have hh : (∫ t in Set.Icc (0:ℝ) 1, g t) ≤ C :=
    (setIntegral_le_integral h.2.1 (Filter.Eventually.of_forall h.1)).trans h.2.2
  simpa [setAverage_eq] using hh

end Paid

end DiagonalDimension

import DiagonalDimension.Replica
import DiagonalDimension.IndependentSum
import RealOverlap.TestArea

/-! Threshold test for one of several independent, not necessarily identical, summands. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable {J : Type*} [Fintype J] [DecidableEq J]

open MeasureTheory
open RealOverlap

def familySum {G : Type*} [AddCommMonoid G] (J : Type*) [Fintype J]
    (f : Ω → G) (x : J → Ω) := ∑ j, f (x j)

def sibling (j : J) (f : Ω → ℝ) (x : J → Ω) := ∑ i ∈ univ.erase j, f (x i)

lemma dispersion_mean (μ : Law Ω) (f : Ω → ℝ) :
    dispersion μ f = mean (indep μ μ) (fun p => |f p.2 - f p.1|) :=
  (mean_indep μ μ (fun x y => |f y - f x|)).symm

lemma sibling_dispersion (ν : J → Law Ω) (f : Ω → ℝ) (j : J) :
    dispersion (joint ν) (sibling j f) ≤ ∑ i ∈ univ.erase j, dispersion (ν i) f := by
  have ht (i : J) : maps (joint ν) (ν i) (fun x => x i) := fun g =>
    expect_at (α:=fun _ => Ω) ν (fun _ => g) i
  rw [dispersion_mean]
  refine (mean_mono _ (g:=fun p : (J → Ω) × (J → Ω) =>
    ∑ i ∈ univ.erase j, |f (p.2 i) - f (p.1 i)|) ?_).trans_eq ?_
  · intro p
    unfold sibling
    rw [←sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  · rw [mean_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [dispersion_mean]
    exact maps_pair _ _ (ht i) (ht i) (fun p => |f p.2 - f p.1|)

variable (ν : J → Law Ω) (f : Ω → ℝ) (j : J)

def digitCost (a : ℝ) :=
  CE (joint ν) (familySum J f) (fun x => decide (f (x j) ≤ a))

lemma digitCost_eq : digitCost ν f j = testCost (ν j) (joint ν) f (sibling j f) := by
  funext a
  have hp := (maps_symm (ν j) (joint ν)).action (single_update ν j)
  have he : (fun p : Ω × (J → Ω) => familySum J f (Function.update p.2 j p.1)) =
      sumKey f (sibling j f) := by
    funext p
    unfold familySum sumKey sibling
    rw [←add_sum_erase _ _ (mem_univ j),Function.update_self]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  unfold digitCost
  rw [←hp.ce]
  change CE (indep (ν j) (joint ν))
    (fun p => familySum J f (Function.update p.2 j p.1))
    (fun p => decide (f (Function.update p.2 j p.1 j) ≤ a)) = _
  simp only [he,Function.update_self]
  rfl

theorem digit_integral : Integrable (digitCost ν f j) ∧
    (∫ a, digitCost ν f j a) ≤ 36 * ∑ i, dispersion (ν i) f := by
  rw [digitCost_eq]
  obtain ⟨hi,h⟩ := threshold_area (ν j) (joint ν) f (sibling j f)
  refine ⟨hi,h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [←add_sum_erase _ _ (mem_univ j)]
  have hx := dispersion_nn (ν j) f
  have hy := dispersion_nn (joint ν) (sibling j f)
  refine le_trans ?_ (add_le_add_right (sibling_dispersion ν f j) (dispersion (ν j) f))
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity,by nlinarith [mul_nonneg hx hy]⟩

end DiagonalDimension

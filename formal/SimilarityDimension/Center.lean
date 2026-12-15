import SimilarityDimension.Ripple

/-! Removing the left-invariant part of a test; centering remains valid at any preceding rotation. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open MeasureTheory Real
variable {u v : Spin E} {f g : Spin E → ℝ} {B δ L : ℝ}

variable [CompactSpace H]


def avgH (H : Subgroup (Spin E)) [CompactSpace H] (f : Spin E → ℝ) (x : Spin E) :=
  ∫ h : H, f (h.val*x) ∂uniformHaar H

def removeH (H : Subgroup (Spin E)) [CompactSpace H] (f : Spin E → ℝ) :=
  fun x => f x - avgH H f x

def Centered (K H : Subgroup (Spin E)) [CompactSpace H] (f : Spin E → ℝ) :=
  ∀ u ∈ K, ∀ x : Spin E, (∫ h : H, f (u*h.val*x) ∂uniformHaar H) = 0

lemma avgH_inv (f : Spin E → ℝ) (hu : u ∈ H) (x : Spin E) :
    avgH H f (u*x) = avgH H f x := by
  unfold avgH
  simpa only [Subgroup.coe_mul,mul_assoc] using
    integral_mul_right_eq_self (μ:=uniformHaar H) (fun h : H => f (h.val*x)) (⟨u,hu⟩ : H)

omit [FiniteDimensional ℝ E] in
lemma avgH_range (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (x : Spin E) :
    |avgH H f x| ≤ B := by
  rw [←Real.norm_eq_abs,avgH]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (haar_integrable (by fun_prop)) (integrable_const B)
    (fun h => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  apply hb

omit [FiniteDimensional ℝ E] in
lemma StepLip.avg (hl : StepLip L f) : StepLip L (avgH H f) := by
  have := hl.cont
  intro x y
  rw [avgH,avgH,←integral_sub (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),
    ←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (haar_integrable (by fun_prop)) (integrable_const (L*dist x y))
    (fun h => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  simpa only [spin_dist_left] using hl (h.val*x) (h.val*y)

omit [FiniteDimensional ℝ E] in
lemma StepLip.remove (hl : StepLip L f) : StepLip (2*L) (removeH H f) := by
  intro x y
  unfold removeH
  rw [show f x-avgH H f x-(f y-avgH H f y) = f x-f y-(avgH H f x-avgH H f y) by ring]
  exact (abs_sub _ _).trans (by linarith only [hl x y,hl.avg (H:=H) x y])

lemma remove_centered (hk : InvariantUnder K H) (hf : StepLip L f) :
    Centered K H (removeH H f) := by
  intro u hu x
  have h1 := hf.cont
  have h2 := (hf.avg (H:=H)).cont
  unfold removeH
  rw [integral_sub (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),sub_eq_zero]
  let F (h k : H) := f (k.val * (u*h.val*x))
  have hi : Integrable (Function.uncurry F) ((uniformHaar H).prod (uniformHaar H)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    unfold Function.uncurry F;fun_prop
  change _ = ∫ h, ∫ k, F h k ∂uniformHaar H ∂uniformHaar H
  rw [integral_integral_swap hi]
  conv_lhs => rw [← show (∫ _ : H, (∫ h : H, f (u*h.val*x) ∂uniformHaar H) ∂uniformHaar H) =
    ∫ h : H, f (u*h.val*x) ∂uniformHaar H by simp]
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  let v : H := ⟨u⁻¹*k.val*u, by simpa using hk _ (K.inv_mem hu) k.val k.property⟩
  rw [←integral_mul_left_eq_self (μ:=uniformHaar H) (fun h : H => f (u*h.val*x)) v]
  simp [F,v,mul_assoc]

end SimilarityDimension

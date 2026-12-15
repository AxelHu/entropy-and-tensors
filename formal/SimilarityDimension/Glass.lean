import SimilarityDimension.EnergyMean
import SimilarityDimension.Sensors

/-! One random block conditioned only on its scalar product. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Metric MeasureTheory Real Filter Topology
variable {b : ℕ} {f : Spin E → ℝ} {B L δ : ℝ}


def pull (x : W A b) (f : Spin E → ℝ) (u : Spin E) := f ((D.O x)⁻¹*u)

def glass (x : W A b) (f : Spin E → ℝ) (u : Spin E) :=
  mean (post (D.law b) D.L x) fun y => D.pull y f u

@[fun_prop] lemma pull_cont (hf : Continuous f) (x : W A b) : Continuous (D.pull x f) := by
  unfold pull; fun_prop

lemma glass_lip (hf : StepLip L f) (x : W A b) : StepLip L (D.glass x f) := by
  intro u v
  rw [glass,glass,←mean_sub]
  refine absorb_mean _ _ fun y => ?_
  simpa only [spin_dist_left] using hf ((D.O y)⁻¹*u) ((D.O y)⁻¹*v)

lemma glass_bound (h : ∀ x, |f x| ≤ B) (x : W A b) (u : Spin E) :
    |D.glass x f u| ≤ B :=
  absorb_mean _ _ fun _ => h _

lemma glass_centered {H : Subgroup (Spin E)} [CompactSpace H]
    (hf : Continuous f) (hc : Centered D.K H f) (x : W A b) :
    Centered D.K H (D.glass x f) := by
  intro u hu w
  unfold glass pull
  simp only [←mul_assoc]
  rw [haar_mean _ (fun y (h : H) => f ((D.O y)⁻¹*u*h.val*w)) (fun _ => by fun_prop)]
  simp_rw [fun y => hc _ (D.K.mul_mem (D.K.inv_mem (D.O_mem y)) hu) w,mean_const]

lemma floor_post (x y : W A b) (he : D.L x = D.L y) :
    D.floorMass b ≤ (post (D.law b) D.L x).p y := by
  have hx := words_pos D.μ D.pos x
  rw [post_p _ _ hx,if_pos he.symm]
  refine (D.floor_le y).trans ((le_div_iff₀ (hx.trans_le ((D.law b).self_le D.L x))).mpr ?_)
  exact mul_le_of_le_one_right ((D.law b).nn _) ((m_mono _ (subset_univ _)).trans (D.law b).total.le)

variable [FiniteDimensional ℝ E]

lemma glass_gap (hf : Continuous f) (x : W A b) :
    mean (indep (post (D.law b) D.L x) (post (D.law b) D.L x))
      (fun p => energy (D.pull p.1 f-D.pull p.2 f)) =
        2*(energy f-energy (D.glass x f)) := by
  rw [energy_variance _ (fun y => D.pull y f) (fun _ => D.pull_cont hf _)]
  simp_rw [show ∀ y : W A b, energy (D.pull y f) = energy f from fun y =>
    energy_shift f ((D.O y)⁻¹),mean_const]
  rfl

lemma pair_wave (f : Spin E → ℝ) (x y : W A b) :
    energy (D.pull x f - D.pull y f) = energy (wave f ((D.O x)⁻¹*D.O y)) := by
  rw [←energy_shift (D.pull x f - D.pull y f) (D.O y)]
  unfold wave
  simp only [Pi.sub_apply,pull,inv_mul_cancel_left,mul_assoc]

end SIFS

end SimilarityDimension

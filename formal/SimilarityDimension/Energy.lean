import SimilarityDimension.PowerNets
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Prod

/-! Elementary quadratic energy on the full orthogonal group. -/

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


scoped instance spinMeasurable : MeasurableSpace (Spin E) := borel _
scoped instance spinBorel : BorelSpace (Spin E) := ⟨rfl⟩

abbrev area (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := uniformHaar (Spin E)

def energy (f : Spin E → ℝ) := ∫ x, (f x)^2 ∂area E

lemma energy_nn (f : Spin E → ℝ) : 0 ≤ energy f := integral_nonneg fun _ => sq_nonneg _

lemma energy_pair (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x*g x ∂area E) ≤ √(energy f) * √(energy g) := by
  let c := ∫ x, f x*g x ∂area E
  have hh : ∀ t : ℝ, energy f*(t*t)+2*c*t+energy g ≥ 0 := by
    intro t
    have h (x : Spin E) : (t*f x+g x)^2 = (f x)^2*(t*t)+2*(f x*g x)*t+(g x)^2 := by ring
    have hi := energy_nn (fun x => t*f x+g x)
    unfold energy at hi
    simp_rw [h] at hi
    rw [integral_add (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),
      integral_add (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),
      integral_mul_const,integral_mul_const,integral_const_mul] at hi
    exact hi
  have hd := discrim_le_zero hh
  unfold discrim at hd
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,sq_sqrt (energy_nn f),sq_sqrt (energy_nn g)]
  change c^2 ≤ _
  nlinarith only [hd]

lemma energy_add (hf : Continuous f) (hg : Continuous g) :
    √(energy (f+g)) ≤ √(energy f) + √(energy g) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have ht : energy (f+g) = energy f + energy g + 2*(∫ x, f x * g x ∂area E) := by
    unfold energy
    simp_rw [show ∀ x, ((f+g) x)^2=(f x)^2+(g x)^2+2*(f x*g x) from
      fun x => by rw [Pi.add_apply]; ring]
    rw [integral_add (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),
      integral_add (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),integral_const_mul]
  linarith only [ht,energy_pair hf hg,sq_sqrt (energy_nn f),sq_sqrt (energy_nn g)]

lemma energy_shift (f : Spin E → ℝ) (u : Spin E) :
    energy (fun x => f (u*x)) = energy f :=
  integral_mul_left_eq_self (μ:=area E) (fun x => (f x)^2) u

lemma energy_bound (hf : Continuous f) (h : ∀ x, |f x| ≤ B) : energy f ≤ B^2 := by
  unfold energy
  refine (integral_mono (haar_integrable (hf.pow 2))
    (integrable_const (μ:=area E) (B^2)) (fun x => sq_le_sq' (abs_le.mp (h x)).1
      (abs_le.mp (h x)).2)).trans ?_
  simp

end SimilarityDimension

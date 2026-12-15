import AffineOverlap.WordBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A quadratic orbit estimate uniform in the left-hand transformation. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical

variable {R E ι : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] (b : Module.Basis ι ℝ R)

/-- At a fixed vector x and old suffix M, take F(g) = M(g x). -/
def orbit (F : R →ₗ[ℝ] E) := ∑ i, ‖F (b i)‖^2

def coeffCost := ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖^2

def orbitCost := ∑ i, coeffCost b * ‖b i‖^2

omit [FiniteDimensional ℝ R] in
lemma orbit_nn (F : R →ₗ[ℝ] E) : 0 ≤ orbit b F :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma coeff_nn : 0 ≤ coeffCost b := sum_nonneg (fun _ _ => sq_nonneg _)

lemma orbitCost_nn : 0 ≤ orbitCost b :=
  sum_nonneg (fun _ _ => mul_nonneg (coeff_nn b) (sq_nonneg _))

lemma coords_le (x : R) :
    ∑ i, ‖b.repr x i‖^2 ≤ coeffCost b * ‖x‖^2 := by
  rw [coeffCost, sum_mul]
  refine sum_le_sum (fun i _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm x) 2

lemma point_le (F : R →ₗ[ℝ] E) (x : R) :
    ‖F x‖^2 ≤ coeffCost b * ‖x‖^2 * orbit b F := by
  have hs : F x = ∑ i, (b.repr x i) • F (b i) := by
    have h := congrArg F (b.sum_repr x)
    simpa only [map_sum, map_smul] using h.symm
  have he : ‖F x‖ ≤ ∑ i, ‖b.repr x i‖ * ‖F (b i)‖ := by
    rw [hs]
    simpa only [norm_smul] using norm_sum_le univ (fun i => b.repr x i • F (b i))
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖b.repr x i‖)
    (fun i => ‖F (b i)‖)).trans ?_
  exact mul_le_mul_of_nonneg_right (coords_le b x) (orbit_nn b F)

def nextForm (F : R →ₗ[ℝ] E) (P : R) := F.comp (LinearMap.mulLeft ℝ P)

theorem orbit_upper (F : R →ₗ[ℝ] E) (P : R) :
    orbit b (nextForm F P) ≤ orbitCost b * ‖P‖^2 * orbit b F := by
  rw [orbit, orbitCost, sum_mul, sum_mul]
  refine sum_le_sum (fun i _ => ?_)
  refine (point_le b F (P * b i)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (orbit_nn b F)
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le P (b i)) 2) (coeff_nn b)
  exact h.trans_eq (by ring)

theorem orbit_lower (F : R →ₗ[ℝ] E) {P Q : R} (h : P * Q = 1) :
    orbit b F ≤ orbitCost b * ‖Q‖^2 * orbit b (nextForm F P) := by
  have he : nextForm (nextForm F P) Q = F := by
    ext x
    change F (P * (Q * x)) = F x
    rw [← mul_assoc,h,one_mul]
  simpa only [he] using orbit_upper b (nextForm F P) Q

end AffineOverlap

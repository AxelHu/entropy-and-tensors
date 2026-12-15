import DiagonalDimension.ManyCuts
import DiagonalDimension.Spread
import AffineOverlap.Dispersion

/-! Cell-conditional paired moments in the coupling notation of the affine estimate. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω K : Type*} [Fintype I] [Fintype Ω]

open RealOverlap

variable (μ : Law Ω) (k : Ω → K)

lemma within_weight (x y : Ω) :
    (AffineOverlap.within μ k).w x y = μ.p x * (post μ k x).p y := by
  rcases (μ.nn x).eq_or_lt with hx|hx
  · simp [AffineOverlap.within,AffineOverlap.both,←hx]
  · rw [post_p _ _ hx]
    simp only [AffineOverlap.within,AffineOverlap.both,mul_ite,mul_zero,mul_div_assoc]

lemma within_average (f : Ω → Ω → ℝ) :
    mean μ (fun x => mean (indep (post μ k x) (post μ k x)) (fun p => f p.1 p.2)) =
      (AffineOverlap.within μ k).avg f := by
  simp_rw [fun x => mean_indep (post μ k x) (post μ k x) f]
  rw [disintegrate_on μ k (fun x y => mean (post μ k x) (f y))
    (fun x y he => by dsimp only;rw [post_eq μ k he])]
  simp only [AffineOverlap.Pairing.avg,within_weight,mean,mul_sum,mul_assoc]

lemma distance_eq (f : Ω → ℝ) : diameterMean μ k f =
    (AffineOverlap.within μ k).avg (fun x y => |f x - f y|) := by
  rw [←within_average]
  unfold diameterMean
  exact mean_eq _ fun x _ => by
    rw [dispersion_mean]
    exact mean_eq _ fun y _ => abs_sub_comm _ _

lemma square_eq (f : Ω → ℝ) :
    mean μ (fun x => spread (post μ k x) f) =
      (AffineOverlap.within μ k).avg (fun x y => |f x - f y| ^ 2) := by
  simp only [sq_abs]
  exact within_average μ k (fun x y => (f x - f y)^2)

lemma distance_equiv (f g : Ω → ℝ) {r : ℝ}
    (he : ∀ x y, k x = k y → |g x - g y| = r * |f x - f y|) :
    diameterMean μ k g = r * diameterMean μ k f := by
  rw [distance_eq,distance_eq,←AffineOverlap.Pairing.scale]
  exact le_antisymm
    ((AffineOverlap.within μ k).mono (fun x y h => (he x y
      (AffineOverlap.within_cell μ k h).symm).le))
    ((AffineOverlap.within μ k).mono (fun x y h => (he x y
      (AffineOverlap.within_cell μ k h).symm).ge))

def lengths (X : Ω → I → ℝ) := ∑ i, diameterMean μ k (fun x => X x i)
def squares (X : Ω → I → ℝ) := ∑ i, mean μ (fun x => axisV (post μ k x) X i)

lemma lengths_nn (X : Ω → I → ℝ) : 0 ≤ lengths μ k X :=
  sum_nonneg fun _ _ => mean_nn _ fun _ => dispersion_nn _ _

lemma squares_nn (X : Ω → I → ℝ) : 0 ≤ squares μ k X :=
  sum_nonneg fun _ _ => mean_nn _ fun _ => axisV_nn _ _ _

end DiagonalDimension

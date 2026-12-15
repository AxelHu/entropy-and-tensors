import DiagonalDimension.Peak
import DiagonalDimension.Refinement

/-! An expanding path of rectangular observations. The cells need not be nested. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω K : Type*} [Fintype I] [Fintype Ω]

structure Ladder (Ω I : Type*) where
  val : ℕ → Ω → I → ℝ
  grow : ∀ j x y i, 2*|val j x i - val j y i| ≤ |val (j+1) x i - val (j+1) y i|

namespace Ladder
variable (L : Ladder Ω I) (μ : Law Ω)

def axis (i : I) : AffineOverlap.Path Ω where
  d j x y := |L.val j x i - L.val j y i|
  nn j x y := abs_nonneg _
  diag j x := by simp
  symm j x y := abs_sub_comm _ _
  tri j x y z := abs_sub_le _ _ _
  grow j x y := L.grow j x y i

def weight (n : ℕ) := ∑ j ∈ range n, peak μ (L.val j)

variable (k : ℕ → Ω → Ω)

def pairing (j : ℕ) := AffineOverlap.within μ (k j)

omit [Fintype I] in
lemma close (h : ∀ j, Fits (L.val j) (k j)) (i : I) (n : ℕ) :
    AffineOverlap.near (L.axis i) (pairing μ k) n :=
  fun j _ x y hp => h j x y (AffineOverlap.within_cell _ _ hp).symm i

lemma lengths_sum (n : ℕ) :
    ∑ j ∈ range n, lengths μ (k j) (L.val j) =
      ∑ i, AffineOverlap.lengthSum (L.axis i) (pairing μ k) n := by
  unfold lengths
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => distance_eq _ _ _

lemma squares_sum (n : ℕ) :
    ∑ j ∈ range n, squares μ (k j) (L.val j) =
      ∑ i, AffineOverlap.squareSum (L.axis i) (pairing μ k) n := by
  unfold squares
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    square_eq μ (k j) (fun x => L.val j x i)

theorem upper (n : ℕ) : L.weight μ n ≤
    (Fintype.card I:ℝ) * (AffineOverlap.budget 0 * AffineOverlap.rate μ) := by
  unfold weight peak
  rw [L.squares_sum μ (fun j => best μ (L.val j))]
  refine (sum_le_sum fun i _ => AffineOverlap.second_budget _ _ n
    (L.close μ (fun j => best μ (L.val j)) (fun j => best_fits μ (L.val j)) i n)).trans_eq ?_
  simp

theorem trade (h : ∀ j, Fits (L.val j) (k j)) (a n : ℕ) :
    ∑ j ∈ range n, lengths μ (k j) (L.val j) ≤
      (Fintype.card I:ℝ) * (AffineOverlap.budget a * AffineOverlap.rate μ) +
      2^a * L.weight μ n := by
  rw [lengths_sum]
  refine (sum_le_sum fun i _ => AffineOverlap.length_trade _ _ a n
    (L.close μ k h i n)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,←squares_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => peak_ge μ _ _ (h j)) (by positivity)) _

end Ladder

end DiagonalDimension

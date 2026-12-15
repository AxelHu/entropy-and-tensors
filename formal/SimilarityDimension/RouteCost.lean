import SimilarityDimension.Route

/-! Sum of the fixed answers, and the single weighted surcharge for moving answers. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real AffineOverlap
variable {Ω R I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

namespace Atlas
variable {D : Atlas Ω R I J} {s m : ℕ}

namespace Route
variable (P : D.Route s m)

def charge (j : ℕ) := (P.step j).move.charge
def receipt (j : ℕ) := (within D.μ (P.k j)).avg (P.charge j)

lemma receipt_nn (j : ℕ) : 0 ≤ P.receipt j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg ((within _ _).nn _ _)
    ((P.step j).move.nn _ _)

lemma moving_price (T : ℕ) :
    (∑ j ∈ range T, P.receipt j) ≤ cutPrice I *
      ∑ j ∈ range T, mean D.μ (D.w (s+j)) := by
  rw [mul_sum]
  exact sum_le_sum fun j _ => (P.step j).move.cheap

lemma fixed_price (T : ℕ) :
    (m:ℝ) * (∑ j ∈ range T, P.fixedCost j) + sideBank D.μ D.r D.Y m (P.k T) ≤
      sideBank D.μ D.r D.Y m (D.start s) + fixedPrice J m *
        ∑ j ∈ range T, mean D.μ (D.w (s+j)) := by
  induction T with
  | zero => simp [P.root]
  | succ j ih =>
    rw [sum_range_succ,sum_range_succ,fixedCost]
    have hp := sideBank_ref D.μ D.r D.Y m (P.k j) (P.l j) (P.step j).move.ref
    linear_combination (P.step j).stay.cheap + hp + ih

omit [Fintype I] [Fintype J] in
lemma wage {T : ℕ} {C : ℝ} (hh : ∀ L : ℕ, (∑ j ∈ range L, mean D.μ (D.w j)) ≤ C) :
    (∑ j ∈ range T, mean D.μ (D.w (s+j))) ≤ C := by
  have h := hh (s+T)
  rw [sum_range_add] at h
  exact (le_add_of_nonneg_left (sum_nonneg (s:=range s)
    (fun j _ => mean_nn D.μ (D.nn j)))).trans h

lemma fixed_total (T : ℕ) {C u : ℝ}
    (hh : ∀ L : ℕ, (∑ j ∈ range L, mean D.μ (D.w j)) ≤ C)
    (hu : ∀ x, (words (post D.μ D.r x) m).H (familySum (Fin m) D.Y) ≤ u) :
    (m:ℝ) * (∑ j ∈ range T, P.fixedCost j) ≤ u + fixedPrice J m * C :=
  (le_add_of_nonneg_right (sideBank_nn D.μ D.r D.Y m (P.k T))).trans
    ((P.fixed_price T).trans (add_le_add (sideBank_cap _ _ _ _ _ hu)
      (mul_le_mul_of_nonneg_left (wage hh) (fixedPrice_nn _))))

end Route
end Atlas

end SimilarityDimension

import SimilarityDimension.RunCost

/-! Only depths admitting an actual separation of the moving coordinates need to be counted. -/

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

open SimilarityOverlap
variable {Γ : Type*} [Fintype Γ] (ν : Law Γ) (hν : ∀ z, 0 < ν.p z)

def Open (j : ℕ) := ∃ x y, P.k j x = P.k j y ∧ P.l j x ≠ P.l j y
def active (t : ℕ) := (range t).filter P.Open
def stages (t : ℕ) := (P.active t).image fun j => 2*j

lemma quiet {j : ℕ} (h : ¬P.Open j) : P.movingCost j = 0 := by
  rw [movingCost,sub_eq_zero]
  exact D.μ.H_congr fun x y => ⟨(P.step j).move.ref x y,
    fun e => Classical.byContradiction fun h' => h ⟨x,y,e,h'⟩⟩

lemma totals (t : ℕ) :
    Band.answerEntropy (P.tree ν hν) (P.stages t) = ∑ j ∈ range t, P.movingCost j := by
  unfold Band.answerEntropy stages active
  rw [sum_image (fun _ _ _ _ e => by omega)]
  simp_rw [tree_H,P.odd,P.even]
  exact sum_subset (filter_subset _ _) (fun i hi h =>
    P.quiet fun he => h (mem_filter.mpr ⟨hi,he⟩))

lemma positions {t i : ℕ} (h : i ∈ P.stages t) : ∃ j < t, P.Open j ∧ 2*j=i := by
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  exact ⟨j,mem_range.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2,e⟩

lemma close_bound (B : Band) (t k : ℕ) :
    B.pairs (P.tree ν hν) (P.stages t) (P.close B.t) k ≤
      exp (-(64*B.t*(B.a*k:ℕ))) * ∑ j ∈ range t, P.receipt j := by
  unfold Band.pairs stages
  rw [sum_image (fun _ _ _ _ e => by omega)]
  refine (sum_le_sum fun j _ => P.near_cost ν hν B.t j (B.a*k)).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => P.receipt_nn j)
    (exp_pos _).le

end Route
end Atlas

end SimilarityDimension

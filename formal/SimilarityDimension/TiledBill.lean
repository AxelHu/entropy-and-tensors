import SimilarityDimension.SideBank

/-! Threshold losses can be pooled over all block records before selecting a shift. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real MeasureTheory

variable {Ω K I : Type*} [Fintype Ω] [Fintype I]

open AffineOverlap

variable {R : Type*} (μ : Law Ω) (r : Ω → R) (Y : Ω → I → ℝ) (m : ℕ) (k k' : Ω → Ω)

variable (X : Ω → I → ℝ)

def tileFee (a : ℝ) :=
  ∑ j : Fin m, ∑ l, costAt (Fin m) μ k (tests X k 4 l) j a

lemma tile_paid : Paid (tileFee μ m k X) (unitCost m 4 * lengths μ k X) := by
  let F := tests X k 4
  have hh := Paid.sum univ (f:=fun j : Fin m => fun t => ∑ l, costAt (Fin m) μ k (F l) j t)
    (B:=fun _ => ∑ l, 36 * (Fintype.card (Fin m):ℝ) * diameterMean μ k (F l)) (fun j _ =>
     Paid.sum univ (f:=fun l => costAt (Fin m) μ k (F l) j)
      (B:=fun l => 36 * (Fintype.card (Fin m):ℝ) * diameterMean μ k (F l))
      (fun l _ => costAt_paid (Fin m) μ k (F l) j))
  unfold F at hh
  rw [sum_const,nsmul_eq_mul,card_univ,←mul_sum,←mul_assoc,Fintype.card_fin,price_tiles,
    ←mul_assoc] at hh
  exact hh

lemma tile_price (a : ℝ) (h : ∀ x y, familySum (Fin m) Y x = familySum (Fin m) Y y →
    familySum (Fin m) X x = familySum (Fin m) X y) :
    bill μ Y m (nextKey X k 4 a) ≤ bill μ Y m k + tileFee μ m k X a := by
  let T := familySum (Fin m) Y
  let F := tests X k 4
  let P := finer (replica (Fin m) k) T
  unfold bill
  refine H_from _ _ _ ((CE_mono _ _ _ (replica (Fin m) (digits F a)) ?_).trans ?_)
  · intro x y h1 h2
    refine Prod.ext (funext fun j => ?_) (Prod.mk.inj h1).2
    exact (representative_eq (finer k (digits F a)) _ _).mpr <|
      Prod.ext (congrFun (Prod.mk.inj h1).1 j) (congrFun h2 j)
  · refine (CE_family _ _ _).trans (sum_le_sum fun j _ =>
      (CE_family _ _ _).trans (sum_le_sum fun l _ => ?_))
    exact CE_coarse (words μ m) P (finer (replica (Fin m) k) (familySum (Fin m) (F l))) _
      (fun x y e => Prod.ext (Prod.mk.inj e).1
        (tile_total X k 4 (Prod.mk.inj e).1 (h _ _ (Prod.mk.inj e).2) l))

end SimilarityDimension

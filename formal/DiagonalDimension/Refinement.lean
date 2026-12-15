import DiagonalDimension.Word
import DiagonalDimension.Disperse
import DiagonalDimension.Tiles

/-! Refine a whole parent partition, charging a multiple of the first paired moment. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω K : Type*} [Fintype I] [Fintype Ω]

variable (μ : Law Ω) (X : Ω → I → ℝ) (k : Ω → K) (M : ℕ)

omit [Fintype I] in
lemma price_test (l : I × Fin (2*M+1)) :
    diameterMean μ k (tests X k M l) = (M:ℝ) * diameterMean μ k (fun x => X x l.1) := by
  refine distance_equiv μ k _ _ ?_
  intro x y e
  simp only [tests,tile,(representative_eq k x y).mpr e,sub_sub_sub_cancel_right,←mul_sub,
    add_sub_add_right_eq_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) M)]

lemma price_tiles :
    ∑ l, diameterMean μ k (tests X k M l) =
      ((2*M+1:ℕ):ℝ) * M * lengths μ k X := by
  rw [Fintype.sum_prod_type,lengths,mul_sum]
  exact sum_congr rfl fun i _ => by simp [price_test,mul_assoc]

def bill (Y : Ω → I → ℝ) (m : ℕ) (k : Ω → K) :=
  (words μ m).H (finer (replica (Fin m) k) (familySum (Fin m) Y))

def unitCost (m M : ℕ) := (m:ℝ) * (36 * m) * (((2*M+1:ℕ):ℝ)*M)

lemma unitCost_nn (m M : ℕ) : 0 ≤ unitCost m M := by unfold unitCost; positivity

variable (Y X' : Ω → I → ℝ) (m : ℕ)

theorem refine_cells (h : Fits X k)
    (step : ∀ x y i, |X' x i - X' y i| ≤ (M:ℝ)*|X x i - X y i|)
    (total : ∀ x y, familySum (Fin m) Y x = familySum (Fin m) Y y →
      familySum (Fin m) X x = familySum (Fin m) X y) :
    ∃ k' : Ω → Ω, Fits X' k' ∧
      bill μ Y m k' ≤ bill μ Y m k + unitCost m M * lengths μ k X := by
  obtain ⟨a,ha,hc⟩ := one_refinement (Fin m) μ k (tests X k M) (familySum (Fin m) Y)
    (fun x y e et => tile_total X k M e (total x y et))
  rw [Fintype.card_fin,price_tiles,←mul_assoc] at hc
  refine ⟨nextKey X k M a,fun x y e i =>
    (step x y i).trans (tile_detect X k M h ha e i),?_⟩
  unfold bill unitCost
  refine (H_from _ _ _ ?_)
  refine (CE_mono _ _ _ _ ?_).trans hc
  intro x y h1 h2
  refine Prod.ext (funext fun j => ?_) (Prod.mk.inj h1).2
  exact (representative_eq (finer k (digits (tests X k M) a)) _ _).mpr <|
    Prod.ext (congrFun (Prod.mk.inj h1).1 j) (congrFun h2 j)

end DiagonalDimension

import SimilarityDimension.TiledBill

/-! Fixed-coordinate answers can be bought from a single common record and a summable endpoint surcharge. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real MeasureTheory

variable {Ω K I : Type*} [Fintype Ω] [Fintype I]

open AffineOverlap

variable {R : Type*} (μ : Law Ω) (r : Ω → R) (Y : Ω → I → ℝ) (m : ℕ) (k k' : Ω → Ω)

def fixedPrice (I : Type*) [Fintype I] (m : ℕ) := unitCost m 4 * Fintype.card I * 2

lemma fixedPrice_nn : 0 ≤ fixedPrice I m := by
  have := unitCost_nn m 4
  unfold fixedPrice
  positivity

variable (X : Ω → I → ℝ) (w : Ω → ℝ)

structure FixedStep (k k' : Ω → Ω) : Prop extends Cuts (tileWidth I) k k' where
  fits : FourFits X k'
  cheap : (m:ℝ) * (μ.H k' - μ.H k) + sideBank μ r Y m k' ≤
    sideBank μ r Y m k + fixedPrice I m * mean μ w

lemma aggregate_paid (h : Fits X k) (hw : Ticket k X w) :
    Paid (fun a => mean μ (fun x => tileFee (post μ r x) m k X a))
      (fixedPrice I m * mean μ w) := by
  refine (Paid.pool μ (f:=fun x => tileFee (post μ r x) m k X)
    (B:=fun x => unitCost m 4 * lengths (post μ r x) k X)
    (fun _ => tile_paid _ _ _ _)).relax ?_
  refine (mean_mono μ (fun x => mul_le_mul_of_nonneg_left
    (lengths_price (post μ r x) k X h hw) (unitCost_nn m 4))).trans_eq ?_
  simp only [mean_left,mean_add,disintegrate,fixedPrice]
  ring

theorem fixed_cut (h : Fits X k) (hw : Ticket k X w)
    (hk : ∀ x y, k x = k y → r x = r y)
    (hg : ∀ x y, familySum (Fin m) Y x = familySum (Fin m) Y y →
      familySum (Fin m) X x = familySum (Fin m) X y) :
    ∃ k' : Ω → Ω, FixedStep μ r Y m X w k k' := by
  obtain ⟨a,ha,he⟩ := (aggregate_paid μ r m k X w h hw).shift
  let k' := nextKey X k 4 a
  have hc := makes_cut k X a
  refine ⟨k',⟨hc,fun x y e i => ?_,?_⟩⟩
  · simpa using tile_detect X k 4 h ha e i
  have hh := mean_mono μ fun x => tile_price (post μ r x) Y m k X a hg
  rw [mean_add,sideBank_eq _ _ _ _ _ hk,sideBank_eq _ _ _ _ _ (fun x y e =>
    hk x y (hc.ref x y e))] at hh
  unfold k'
  linear_combination hh + he

end SimilarityDimension

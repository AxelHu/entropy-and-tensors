import SimilarityDimension.Down
import SimilarityDimension.Pullback

/-! Changing the ambient grid when passing to a quotient has uniformly bounded cost in each direction. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Submodule
variable (V : Submodule ℝ E) (h : D.Stable V)

lemma down_full (hf : D.Full) : (D.down V h).Full := by
  intro x W hw
  apply pre_top
  apply hf (x:E)
  intro a y hy
  rw [pre_mem,map_sub,out_val] at hy ⊢
  rw [←D.down_letter]
  exact hw _ _ hy

lemma down_lower (n : ℕ) :
    D.proj V n ≤ (D.down V h).reading n + cellFee E (finrank ℝ Vᗮ) := by
  rw [reading,show (D.down V h).L (n:=n) = D.L from funext (D.down_L V h)]
  refine CE_upper (D.law n) _ _ _ ?_
  refine reading_fee (D.law n) _ (fun x => shadow V (D.P x)) fun x y he => ?_
  have hh : ‖(D.down V h).P y - (D.down V h).P x‖ ≤ finrank ℝ Vᗮ := bucket_bound he
  rw [D.down_P,D.down_P] at hh
  exact hh

lemma down_upper (n : ℕ) :
    (D.down V h).reading n ≤ D.proj V n + cellFee Vᗮ (finrank ℝ E) := by
  rw [reading,show (D.down V h).L (n:=n) = D.L from funext (D.down_L V h)]
  refine CE_upper (D.law n) _ _ _ ?_
  refine reading_fee _ _ (D.down V h).P fun x y he => ?_
  rw [D.down_P,D.down_P]
  exact bucket_bound he

lemma down_twice (W : Submodule ℝ Vᗮ) (n : ℕ) :
    D.proj (pre V W) n ≤ (D.down V h).proj W n + cellFee E (finrank ℝ Vᗮ) := by
  rw [proj,proj,show (D.down V h).L (n:=n) = D.L from funext (D.down_L V h)]
  refine CE_upper (D.law n) _ _ _ ?_
  refine reading_fee _ _ (fun x => shadow (pre V W) (D.P x)) fun x y he => ?_
  have hh : ‖shadow W ((D.down V h).P y) - shadow W ((D.down V h).P x)‖ ≤ finrank ℝ Vᗮ :=
    bucket_bound he
  rw [D.down_P,D.down_P,←map_sub,←map_sub] at hh
  rw [←map_sub]
  exact (pre_norm V W _).trans hh


end SIFS

end SimilarityDimension

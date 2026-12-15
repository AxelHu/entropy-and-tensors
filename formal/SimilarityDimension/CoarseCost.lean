import SimilarityDimension.Angular

/-! The initial partition costs the reading entropy, the record, and a linear charge for the initial depth. -/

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

variable (V : Submodule ℝ E) {k : ℕ} {c d : ℝ} {b f : ℕ}

omit [FiniteDimensional ℝ E] in
lemma op_rot (x y : W A n) : ‖mat (D.O x)-mat (D.O y)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  change ‖D.O x z-D.O y z‖ ≤ _
  simpa [two_mul] using norm_sub_le (D.O x z) (D.O y z)

lemma gap_Q (x y : W A n) (he : D.Q x = D.Q y) :
    D.Gap x y ≤ ((finrank ℝ E+2:ℕ):ℝ) := by
  rw [Gap,Prod.norm_def,max_le_iff]
  push_cast
  exact ⟨(bucket_bound he).trans (by simp),(D.op_rot x y).trans (by simp)⟩

def baseFee (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℕ) :=
  ((Fintype.card (Entries E):ℝ)+Fintype.card (Axes E)) *
    (Real.log (2*((finrank ℝ E:ℝ)+2)+1) + s * Real.log 4)

lemma label_fee {I : Type*} [Fintype I] (f : W A n → I → ℝ)
    (hf : ∀ x y i, |f x i-f y i| ≤ D.Gap x y) (s : ℕ) :
    CE (D.law n) D.Q (tags (amp f s)) ≤ (Fintype.card I:ℝ) *
      (Real.log (2*((finrank ℝ E:ℝ)+2)+1) + s * Real.log 4) := by
  refine (close_fee _ _ _ (n:=4^s*(finrank ℝ E+2)) (fun x y _ _ he i => ?_)).trans ?_
  · rw [amp_gap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ((hf _ _ _).trans (D.gap_Q _ _ he)) (by positivity)
  unfold DiagonalDimension.fee
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (by linarith [one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n:=s)])

variable {D V}

theorem start_price (L : D.Record V n k c b) {w : ℕ → W A n → ℝ}
    (h : D.Wallet (factor E) w) (s : ℕ) :
    (D.law n).H ((atlas L h).start s) ≤ c + D.reading n + baseFee E s := by
  let r := L.label
  let g := finer r D.Q
  let X := tags (amp (D.moving (n:=n) V) s)
  let Y := tags (amp (D.still (n:=n) V) s)
  have hq : (D.law n).H g ≤ c + D.reading n := by
    rw [show g = finer r D.Q from rfl,H_couple]
    exact add_le_add L.price (CE_coarse _ _ _ _ fun x y e =>
      (Prod.mk.inj (Prod.mk.inj (L.reveal _ _ e)).1).2)
  have he : CE (D.law n) g (finer X Y) ≤ baseFee E s := by
    refine (CE_coarse _ g D.Q _ (fun _ _ e => (Prod.mk.inj e).2)).trans ?_
    rw [baseFee,add_mul]
    exact (CE_pair_le _ _ _ _).trans (add_le_add
      (D.label_fee (D.moving V) (D.moving_bound V) s)
      (D.label_fee (D.still V) (D.still_bound V) s))
  refine ((D.law n).H_mono _ (finer g (finer X Y)) ?_).trans
    ((H_couple _ _ _).le.trans (add_le_add hq he))
  intro x y e
  exact (representative_eq (finer r (finer X Y)) x y).mpr
    (Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj e).2)

end SIFS

end SimilarityDimension

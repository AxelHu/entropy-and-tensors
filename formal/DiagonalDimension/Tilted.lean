import DiagonalDimension.Contact

/-! Count branches by their conditional grid mass, not by the number of letters. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable {R : ℕ}

variable [Fintype I]

def boxFee (I : Type*) [Fintype I] (R : ℕ) := fee I (2*(2*R+1)+1)

def bins (R : ℕ) (S : Finset I) (z r : I → ℝ) :=
  box (fun i => tag (keep S (z/r)) i - (2*R+1:ℕ)) (fun _ => 2*(2*R+1)+1)

omit [Fintype A] in
lemma bins_cap (R : ℕ) (S : Finset I) (z r : I → ℝ) :
    ((bins R S z r).card:ℝ) ≤ Real.exp (boxFee I R) := by
  unfold bins boxFee fee
  rw [←Real.log_pow,Real.exp_log (by positivity)]
  exact (box_card _ _).trans_eq (by simp)

lemma hit_bins (hr : D.Radius R) {S : Mask I (n+1)} {e z : I → ℝ} {a : A} {x : W A n}
    (h : D.Contact R S e z (prepend a x)) :
    D.nearCell (S 0) a ∈ bins R (S 0) z (D.r a) := by
  refine box_close (x:=keep (S 0) (D.b a) / D.r a) (y:=keep (S 0) (z/D.r a)) ?_
  intro i
  by_cases hi : i ∈ S 0
  · simpa [hi] using h.active hr hi
  simp [hi]
  positivity

def marked (R : ℕ) (S : Mask I n) (e z : I → ℝ) (x : W A n) :=
  if D.Contact R S e z x then Real.exp (D.lowSum S x) else 0

lemma tilt (hr : D.Radius R) (S : Mask I n) (hs : Antitone S) (e z : I → ℝ) :
    mean (D.law n) (D.marked R S e z) ≤ Real.exp (n*boxFee I R) := by
  induction n generalizing e z with
  | zero =>
    refine le_trans (mean_mono _ (g:=fun _ => (1:ℝ)) (fun x => ?_)) (by simp)
    unfold marked
    split <;> simp [lowSum]
  | succ n ih =>
    rw [mean_cons]
    let g a := if D.nearCell (S 0) a ∈ bins R (S 0) z (D.r a) then
      Real.exp (D.fineInfo (S 0) a) else 0
    have hpos (a : A) : 0 ≤ g a := by unfold g;split <;> positivity
    have hmean : mean D.μ g ≤ Real.exp (boxFee I R) := by
      refine le_trans ?_ (
        surprise_budget D.μ D.r (D.nearCell (S 0)) (bins R (S 0) z) (bins_cap R (S 0) z))
      refine mean_mono _ fun a => ?_
      by_cases ha : D.nearCell (S 0) a ∈ bins R (S 0) z (D.r a) <;> simp [g,ha,fineInfo]
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ (boxFee I R),Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hmean (Real.exp_pos _).le)
    rw [←mean_right]
    refine mean_mono _ fun a => le_trans ?_ (mul_le_mul_of_nonneg_left
      (ih (future S) (future_anti hs) (D.smaller a e) (D.pull a z)) (hpos a))
    rw [←mean_left]
    refine mean_mono _ fun x => ?_
    by_cases hh : D.Contact R S e z (prepend a x)
    · simp only [marked,if_pos hh,if_pos (hh.next hs),g,if_pos (D.hit_bins hr hh),
        D.low_pre,Real.exp_add,le_refl]
    rw [marked,if_neg hh]
    exact mul_nonneg (hpos a) (by unfold marked;split <;> positivity)

end DIFS

end DiagonalDimension

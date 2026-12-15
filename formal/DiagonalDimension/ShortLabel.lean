import DiagonalDimension.Wordsum
import DiagonalDimension.Horizon
import DiagonalDimension.Mixture

/-! Entropy after giving the single-letter linear parts, including sum and mesh bounds. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

def fiber (x : W A n) := post (D.law n) D.colors x
def colorCost := D.μ.H D.r

lemma law_pos (x : W A n) : 0 < (D.law n).p x := words_pos D.μ D.pos x

lemma fiber_pos {x y : W A n} : 0 < (D.fiber x).p y ↔ D.colors y = D.colors x := by
  rw [fiber,post_pos _ _ (D.law_pos x),and_iff_right (D.law_pos y)]

lemma colors_cost (n : ℕ) : (D.law n).H D.colors = (n:ℝ) * D.colorCost := by
  simpa [colorCost] using replica_entropy (Fin n) D.μ D.r

variable (S : Finset I)

lemma sum_code (m : ℕ) (x : W A n) :
    sumEntropy (D.fiber x) (D.P S (n:=n)) m ≤
      (n:ℝ) * (Fintype.card A:ℝ) * Real.log (m+1) := by
  have hh {y : W (W A n) m} (hy : 0 < (words (D.fiber x) m).p y) (i : Fin m) :
      D.colors (y i) = D.colors x :=
    D.fiber_pos.mp ((maps_entry _ i).positive hy)
  refine (H_mono_on (words (D.fiber x) m) _ countCode
    (fun y z hy hz e => D.P_counts S x y z (hh hy) (hh hz) e)).trans ?_
  refine ((words (D.fiber x) m).H_bound countCode).trans_eq ?_
  simp [Real.log_pow,mul_assoc]

lemma exact_after_colors (n : ℕ) :
    D.E S n ≤ (n:ℝ)*D.colorCost +
      mean (D.law n) (fun x => (D.fiber x).H (D.P S)) := by
  rw [←colors_cost]
  change _ ≤ _ + mean _ (fun x => (post _ D.colors x).H _)
  rw [←CE_eq,←H_couple]
  refine (D.law n).H_mono _ _ ?_
  intro x y e
  have hl := D.L_colors (Prod.mk.inj e).1
  refine Prod.ext hl (funext fun i => ?_)
  have h := congrFun (Prod.mk.inj e).2 i
  simp only [P,Pi.div_apply,hl] at h
  exact (div_left_inj' (D.Lne y i)).mp h

variable [Fintype I]

def meshFee (I : Type*) [Fintype I] (ε : ℝ) := fee I (2*⌈ε⁻¹⌉₊+1)

lemma coarse_after_colors (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    mean (D.law n) (fun x => (D.fiber x).H (tags (fun y i => D.P S y i / ε))) ≤
    D.F S n + meshFee I ε := by
  unfold fiber
  rw [←CE_eq]
  refine le_trans (CE_upper _ _ _ (tags (D.P S)) ?_)
    (add_le_add_left (CE_coarse _ _ D.L _ (fun _ _ h => D.L_colors h)) _)
  refine close_fee _ _ (fun y i => D.P S y i / ε) (n:=⌈ε⁻¹⌉₊) ?_
  intro x y _ _ e i
  rw [←sub_div,abs_div,abs_of_pos he]
  have hs := same_cell (x:=D.P S y i) (y:=D.P S x i) (congrFun e i)
  refine (div_le_div_of_nonneg_right hs he.le).trans ?_
  rw [one_div]
  exact Nat.le_ceil _

end DIFS

end DiagonalDimension

import SimilarityDimension.Thin
import SimilarityDimension.SplitProjected
import SimilarityDimension.Submod

/-! Zero normalized rank slack is closed under joins and rotated preimages. -/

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

variable (V : Submodule ℝ E)

def slack (n : ℕ) :=
  D.proj V n + n * (finrank ℝ V * D.chi) + D.loss - D.reading n

lemma slack_nn (n : ℕ) : 0 ≤ D.slack V n := sub_nonneg.mpr (D.deletion V n)

def Saturated := Thin (D.slack V)

lemma bot_saturated : D.Saturated ⊥ := by
  simpa only [slack,proj_bot,finrank_bot,Nat.cast_zero,zero_mul,mul_zero,add_zero,
    add_sub_cancel_left,Saturated,Thin] using Thin.const D.loss

lemma saturated_of_bound (c : ℝ) (h : ∀ n : ℕ,
    D.proj V n ≤ n * (D.s - finrank ℝ V * D.chi) + c) : D.Saturated V := by
  refine ((thin_error D.reading_limit).add (Thin.const (c+D.loss))).sandwich
    (D.slack_nn V) fun n => ?_
  unfold slack errorAt
  linarith [h n]

lemma sup_saturated {V W : Submodule ℝ E} (hv : D.Saturated V) (hw : D.Saturated W) :
    D.Saturated (V ⊔ W) := by
  obtain ⟨c,hc⟩ := D.proj_submod V W
  unfold Saturated at hv hw
  refine ((hv.add hw).add (Thin.const c)).sandwich (D.slack_nn _) fun n => ?_
  have he := D.slack_nn (V ⊓ W) n
  have hd : (finrank ℝ ↥(V ⊔ W) : ℝ) + finrank ℝ ↥(V ⊓ W) =
      finrank ℝ V + finrank ℝ W := by exact_mod_cast V.finrank_sup_add_finrank_inf_eq W
  unfold slack at *
  linarith [hc n,congrArg (fun x : ℝ => n * (x * D.chi)) hd]

lemma mean_slack (m n : ℕ) :
    mean (D.law m) (fun w => D.slack (turn V (D.O w)) n) ≤
    D.slack V (m+n) + errorAt D.reading D.s n + (2*D.toll + m*D.s) := by
  simp only [slack,turn_dim,errorAt,sub_eq_add_neg]
  rw [mean_add,mean_add,mean_add,mean_const,mean_const,mean_const]
  push_cast
  have hr := D.reading_upper (m+n)
  push_cast at hr
  linarith [D.proj_super V m n,D.proj_nn V m,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ V))
      D.chi_pos.le)]

lemma turn_saturated (hv : D.Saturated V) (w : W A m) :
    D.Saturated (turn V (D.O w)) := by
  unfold Saturated at hv
  refine (((((hv.shift m).add (thin_error D.reading_limit)).add
    (Thin.const (2*D.toll + m*D.s)))).scale ((D.law m).p w)⁻¹).sandwich
      (D.slack_nn _) fun n => ?_
  rw [le_inv_mul_iff₀ (words_pos D.μ D.pos w)]
  refine le_trans ?_ (D.mean_slack V m n)
  exact single_le_sum (f := fun v : W A m => (D.law m).p v * D.slack (turn V (D.O v)) n)
    (fun v _ => mul_nonneg ((D.law m).nn _) (D.slack_nn _ _)) (mem_univ w)

end SIFS

end SimilarityDimension

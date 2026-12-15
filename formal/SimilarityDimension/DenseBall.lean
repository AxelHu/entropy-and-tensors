import SimilarityDimension.Tubes
import DiagonalDimension.AverageEvents

/-! At any resolution a single large piece controls the mass of centres in abnormally heavy balls. -/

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

open Metric MeasureTheory Filter Topology
variable [MeasurableSpace E] [BorelSpace E]

open Real

lemma patch_bound {g : W A n → Prop} {M r : ℝ}
    (hh : ∀ z : E, mean (D.law n) (fun x =>
      if g x ∧ ‖D.B x-z‖ ≤ r then 1 else 0) ≤ M) :
    mean (D.law n) (fun x => if g x then D.measure.real (ball (D.B x) r) else 0) ≤ M := by
  have ht := average_events D.measure (univ.filter g) (D.law n).p
    (fun x => ball (D.B x) r) (fun _ _ => measurableSet_ball) (C:=M)
  simp only [mean,sum_filter,ite_mul,zero_mul,mul_comm ((D.law n).p _)] at ht ⊢
  refine ht (fun z => le_trans ?_ (hh z))
  refine sum_le_sum (fun x _ => ?_)
  dsimp only
  have hp := (D.law n).nn x
  by_cases h : g x ∧ ‖D.B x-z‖ ≤ r
  · rw [if_pos h,mul_one]
    split_ifs <;> simp [hp]
  rw [if_neg h,mul_zero]
  by_cases he : g x
  · rw [if_pos he,if_neg]
    intro hz
    exact h ⟨he,by rw [←dist_eq_norm,dist_comm]; exact (mem_ball.mp hz).le⟩
  rw [if_neg he]

def inflate := Real.log ((D.radius:ℝ)+1)

lemma dense_centres {M e t : ℝ}
    (ht : t ≤ n*D.low)
    (hp : Piece (D.law n) D.B (exp (-(t-D.inflate))) M e) (v : ℝ) :
    D.measure.real {z | exp (-v) < D.measure.real (ball z (exp (-t)))} ≤ e + exp v*M := by
  obtain ⟨g,hg,hh⟩ := hp
  refine (D.coupling n _).trans ?_
  have hc := D.patch_bound hh
  refine le_trans ?_ (add_le_add hg (mul_le_mul_of_nonneg_left hc (exp_pos v).le))
  rw [←mean_left,←mean_add]
  refine mean_mono _ fun x => ?_
  by_cases h : g x
  · simp only [h,if_true,zero_add]
    unfold touches
    split
    · rename_i hw
      obtain ⟨z,hz,hz'⟩ := hw
      have he : dist z (D.B x) ≤ exp (-t)*D.radius :=
        (mem_closedBall.mp hz').trans (mul_le_mul_of_nonneg_right
          (exp_le_exp.mpr (neg_le_neg (ht.trans (D.low_le _)))) (by positivity))
      rw [←inv_mul_le_iff₀ (exp_pos _),←exp_neg,mul_one]
      refine (le_of_lt hz).trans (measureReal_mono (ball_subset_ball' ?_))
      rw [neg_sub,sub_eq_add_neg,exp_add,inflate,exp_log (by positivity)]
      linarith
    · exact mul_nonneg (exp_pos _).le measureReal_nonneg
  simp only [h,if_false,mul_zero,add_zero,touches]
  split <;> simp


end SIFS

end SimilarityDimension

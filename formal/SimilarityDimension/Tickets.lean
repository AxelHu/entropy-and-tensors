import SimilarityDimension.Information

/-! Finite sampling with a collection of nonnegative tickets normalized only in aggregate. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ X Y : Type*} [Fintype Ω] [Fintype Γ]

variable {I B : Type*} [Fintype I] [Fintype B]

structure Tickets (μ : Law Ω) (I : Type*) [Fintype I] where
  v : I → Ω → ℝ
  nn : ∀ i x, 0 ≤ v i x
  total : ∑ i, mean μ (v i) = 1

namespace Tickets
variable {μ : Law Ω} {σ : Law Γ} (T : Tickets μ I)

def law : Law (I × Ω) where
  p x := μ.p x.2 * T.v x.1 x.2
  nn x := mul_nonneg (μ.nn _) (T.nn _ _)
  total := by rw [Fintype.sum_prod_type]; exact T.total

lemma pos {x : I × Ω} (hx : 0 < T.law.p x) : 0 < T.v x.1 x.2 :=
  pos_of_mul_pos_right hx (μ.nn _)

lemma calc_mean (f : I × Ω → ℝ) : mean T.law f =
    ∑ i, mean μ (fun x => T.v i x * f (i,x)) := by
  simp only [mean,Fintype.sum_prod_type,law,mul_assoc]

lemma calc_extra (ν : Law B) (f : (I × Ω) × B → ℝ) :
    mean (indep T.law ν) f =
    ∑ i, mean (indep μ ν) (fun x => T.v i x.1 * f ((i,x.1),x.2)) := by
  rw [mean_indep T.law ν (fun x y => f (x,y)),calc_mean]
  simp_rw [fun i => mean_indep μ ν (fun x y => T.v i x * f ((i,x),y)),mean_left]

lemma lower {a : ℝ} (hv : ∀ x, a ≤ ∑ i, T.v i x) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    a * mean μ f ≤ mean T.law (fun x => f x.2) := by
  rw [calc_mean,←mean_left,←mean_sum]
  refine mean_mono _ fun x => ?_
  change a*f x ≤ ∑ j, T.v j x * f x
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (hv x) (hf _)

def pull {e : Γ → Ω} (he : maps σ μ e) : Tickets σ I where
  v i x := T.v i (e x)
  nn i x := T.nn i _
  total := by simp_rw [fun i => he (T.v i)]; exact T.total

lemma lift {e g : Γ → Ω} (he : maps σ μ e) (hg : maps σ μ g)
    (h : ∀ i x, 0 < σ.p x → T.v i (e x) = T.v i (g x)) :
    maps (T.pull he).law T.law (fun x => (x.1,g x.2)) := by
  intro f
  rw [calc_mean,calc_mean]
  refine sum_congr rfl fun i _ => ?_
  rw [←hg (fun x => T.v i x * f (i,x))]
  exact mean_eq _ fun x hx => congrArg (· * f (i,g x)) (h i x hx)

end Tickets

end SimilarityDimension

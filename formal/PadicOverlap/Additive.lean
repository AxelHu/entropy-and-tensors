import PadicOverlap.Product

/-! Additivity of entropy for finite independent variables, including zero atoms. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {Ω : Type*} [Fintype Ω]

lemma H_id (μ : Law Ω) : μ.H id = -∑ x, μ.p x * Real.log (μ.p x) := by
  have h (x : Ω) : cell id x = {x} := by ext; simp
  simp [H, h, mass]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, Law (α i))

lemma H_product : (joint μ).H id = ∑ i, (μ i).H id := by
  simp only [H_id, sum_neg_distrib]
  congr 1
  calc
    _ = ∑ x, ∑ i, (joint μ).p x * Real.log ((μ i).p (x i)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum]
      by_cases hz : (joint μ).p x = 0
      · simp [hz]
      have hn (i) : (μ i).p (x i) ≠ 0 := by
        intro hi
        exact hz (prod_eq_zero (mem_univ i) hi)
      rw [show (joint μ).p x = ∏ i, (μ i).p (x i) from rfl,
          Real.log_prod (fun i _ => hn i)]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => expect_at μ (fun j a => Real.log ((μ j).p a)) i

end Law

end PadicOverlap

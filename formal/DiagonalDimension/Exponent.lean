import DiagonalDimension.System

/-! Lyapunov exponents in natural logarithms and expected block scale. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

def chi (i : I) : ℝ := mean D.μ (fun a => -Real.log |D.r a i|)

include D in
lemma nonempty : Nonempty A := by
  by_contra! h
  have := D.μ.total
  simp at this

lemma chi_pos (i : I) : 0 < D.chi i := by
  letI := D.nonempty
  exact sum_pos (s:=univ) (fun a _ => mul_pos (D.pos a)
    (neg_pos.mpr <| Real.log_neg (D.rpos a i) (D.rlt a i))) univ_nonempty

lemma L_log (x : W A n) (i : I) :
    -Real.log |D.L x i| = ∑ j, -Real.log |D.r (x j) i| := by
  rw [L_prod,abs_prod,Real.log_prod (fun j _ => (D.rpos (x j) i).ne'),sum_neg_distrib]

lemma L_mean (n : ℕ) (i : I) :
    mean (D.law n) (fun x => -Real.log |D.L x i|) = (n:ℝ)*D.chi i := by
  simp_rw [L_log]
  exact mean_entries D.μ (fun a => -Real.log |D.r a i|) n

lemma mean_log (S : Finset I) (n : ℕ) (c : ℝ) :
    mean (D.law n) (fun x => ∑ i ∈ S, (c - Real.log |D.L x i|)) =
      (S.card:ℝ) * c + (n:ℝ) * ∑ i ∈ S, D.chi i := by
  simp only [sub_eq_add_neg,mean_sum,mean_add,mean_const,L_mean,sum_add_distrib,
    sum_const,nsmul_eq_mul,mul_sum]

end DIFS

end DiagonalDimension

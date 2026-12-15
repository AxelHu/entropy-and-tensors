import BilinearMoments.Gaps
import Mathlib.Data.Real.Basic

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


namespace Lines
variable {A : Lines ι l} (Q : ℝ)

def term (j : ℕ) (A : Lines ι l) (i : ι) : ℝ :=
  Q ^ A.size i / Q ^ (j*A.width i)

lemma term_le (T : A.Race j) (i : ι) (hQ : 1 ≤ Q)
    (hx : A.line j i + n ≤ A.line j T.first) :
    term Q j A i ≤ Q ^ T.level / Q ^ n := by
  have hq : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have he : A.size i + n ≤ T.level + j*A.width i := by
    have hy := T.level_eq
    unfold line at hx hy
    omega
  unfold term
  rw [div_le_div_iff₀ (by positivity) (by positivity),←pow_add,←pow_add]
  exact pow_le_pow_right₀ hQ he

variable [Fintype ι]

lemma crude (T : A.Race j) (hQ : 1 ≤ Q) (hc : (Fintype.card ι:ℝ) ≤ Q^m) :
    ∑ i, term Q j A i ≤ Q^(T.level+m) := by
  have hq : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hi (i : ι) (_ : i ∈ univ) : term Q j A i ≤ Q^T.level := by
    simpa using term_le Q T i (n := 0) hQ (by simpa using T.winner i)
  have h := sum_le_card_nsmul _ _ _ hi
  rw [card_univ,nsmul_eq_mul] at h
  rw [add_comm,pow_add]
  exact h.trans (mul_le_mul_of_nonneg_right hc (by positivity))

lemma fine (T : A.Race j) (hQ : 1 ≤ Q) (hc : (Fintype.card ι:ℝ) ≤ Q^m) :
    ∑ i, term Q j A i ≤ Q^T.level + Q^m * (Q^T.level / Q^T.gap) := by
  have hq : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  rw [← add_sum_erase _ _ (mem_univ T.first)]
  apply add_le_add
  · simpa using term_le Q T T.first (n := 0) hQ (by simp)
  have hi (i : ι) (h : i ∈ univ.erase T.first) :
      term Q j A i ≤ Q^T.level / Q^T.gap := by
    apply term_le Q T i hQ
    rw [T.gap_eq]
    have := T.runner i (mem_erase.mp h).1
    omega
  have h := sum_le_card_nsmul _ _ _ hi
  rw [nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact le_trans (by exact_mod_cast card_le_univ (univ.erase T.first)) hc
end Lines


end BilinearMoments
end

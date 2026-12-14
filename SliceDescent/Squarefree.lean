import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Squarefree monomials are independent over squares in countably
many variables, by separating exponent parity classes. -/
namespace SliceDescent
open Finset MvPolynomial
noncomputable section

abbrev Poly := MvPolynomial ℕ (ZMod 2)
variable {n : ℕ}

def indicator (A : Finset (Fin n)) : ℕ →₀ ℕ := ∑ i ∈ A, Finsupp.single i.val 1

lemma indicator_val (A : Finset (Fin n)) (j : Fin n) :
    indicator A j.val = if j ∈ A then 1 else 0 := by
  rw [indicator,Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply,← Fin.ext_iff]
  simp

lemma distinguish {A B : Finset (Fin n)} {v w : ℕ →₀ ℕ}
    (h : indicator A + 2 • v = indicator B + 2 • w) : A = B := by
  ext j
  have he := DFunLike.congr_fun h j.val
  simp only [Finsupp.add_apply,indicator_val,Finsupp.smul_apply,smul_eq_mul] at he
  split_ifs at he <;> simp_all <;> omega

lemma even_support {f : Poly} {u : ℕ →₀ ℕ} (h : coeff u (f^2) ≠ 0) :
    ∃ v : ℕ →₀ ℕ, 2 • v = u := by
  rw [← map_frobenius_expand 2] at h
  have hs := support_map_subset _ _ (mem_support_iff.mpr h)
  rw [support_expand f (by decide : 2 ≠ 0)] at hs
  obtain ⟨v,_,hv⟩ := mem_image.mp hs
  exact ⟨_,hv⟩

lemma off_block {A B : Finset (Fin n)} {v : ℕ →₀ ℕ} {f : Poly} (h : B ≠ A) :
    coeff (indicator A + 2 • v) (monomial (indicator B) 1 * f^2) = 0 := by
  rw [coeff_monomial_mul']
  split
  · rename_i he
    rw [one_mul]
    by_contra hn
    obtain ⟨w,hw⟩ := even_support hn
    apply h
    exact distinguish ((congrArg (indicator B + ·) hw).trans (add_tsub_cancel_of_le he))
  · rfl

theorem independent_poly {f : Finset (Fin n) → Poly}
    (h : ∑ A : Finset (Fin n), (∏ i ∈ A, X i.val) * f A ^ 2 = 0) : f = 0 := by
  have he (A : Finset (Fin n)) :
      (∏ i ∈ A, X i.val : Poly) = monomial (indicator A) 1 := by
    rw [indicator,monomial_sum_one]
    rfl
  simp_rw [he] at h
  funext A
  suffices f A ^ 2 = 0 from (eq_zero_of_pow_eq_zero this)
  ext u
  rw [coeff_zero]
  by_contra hn
  obtain ⟨v,rfl⟩ := even_support hn
  have hh := congrArg (coeff (indicator A + 2 • v)) h
  rw [coeff_sum,Fintype.sum_eq_single A,coeff_monomial_mul,one_mul,coeff_zero] at hh
  · exact hn hh
  · intro B hB; exact off_block hB

end
end SliceDescent

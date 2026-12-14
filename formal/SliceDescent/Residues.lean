import SliceDescent.Carry
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Digit monomials over p-th powers: different residue classes of
multidegrees cannot cancel. -/
namespace SliceDescent.Prime
open Finset
noncomputable section
variable {p r d : ℕ}

open MvPolynomial
variable [Fact p.Prime]
abbrev Poly (p : ℕ) := MvPolynomial ℕ (ZMod p)

def index (a : Digits p r) : ℕ →₀ ℕ := ∑ i : Fin r, Finsupp.single i.val (a i).val

omit [Fact p.Prime] in
lemma index_val (a : Digits p r) (j : Fin r) :
    index a j.val = (a j).val := by
  rw [index,Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply,← Fin.ext_iff]
  simp

lemma distinguish {a b : Digits p r} {v w : ℕ →₀ ℕ}
    (h : index a + p • v = index b + p • w) : a = b := by
  funext j
  have he := DFunLike.congr_fun h j.val
  simp only [Finsupp.add_apply,index_val,Finsupp.smul_apply,smul_eq_mul] at he
  simpa using congrArg (fun t : ℕ => (t:ZMod p)) he

lemma power_support {f : Poly p} {u : ℕ →₀ ℕ} (h : coeff u (f^p) ≠ 0) :
    ∃ v : ℕ →₀ ℕ, p • v = u := by
  rw [← map_frobenius_expand p] at h
  have hs := support_map_subset _ _ (mem_support_iff.mpr h)
  rw [support_expand f (Fact.out : p.Prime).ne_zero] at hs
  obtain ⟨v,_,hv⟩ := mem_image.mp hs
  exact ⟨_,hv⟩

lemma off_block {a b : Digits p r} {v : ℕ →₀ ℕ} {f : Poly p} (h : b ≠ a) :
    coeff (index a + p • v) (monomial (index b) 1 * f^p) = 0 := by
  rw [coeff_monomial_mul']
  split
  · rename_i he
    rw [one_mul]
    by_contra hn
    obtain ⟨w,hw⟩ := power_support hn
    exact h (distinguish ((congrArg (index b + ·) hw).trans (add_tsub_cancel_of_le he)))
  · rfl

theorem independent_poly {f : Digits p r → Poly p}
    (h : ∑ a : Digits p r, (∏ i, X i.val ^ (a i).val) * f a ^ p = 0) : f = 0 := by
  have he (a : Digits p r) :
      (∏ i : Fin r, X i.val ^ (a i).val : Poly p) = monomial (index a) 1 := by
    rw [index,monomial_sum_one]
    simp only [X_pow_eq_monomial]
  simp_rw [he] at h
  funext a
  suffices f a ^ p = 0 from eq_zero_of_pow_eq_zero this
  ext u
  rw [coeff_zero]
  by_contra hn
  obtain ⟨v,rfl⟩ := power_support hn
  have hh := congrArg (coeff (index a + p • v)) h
  rw [coeff_sum,Fintype.sum_eq_single a,coeff_monomial_mul,one_mul,coeff_zero] at hh
  · exact hn hh
  · intro b hb; exact off_block hb

end
end SliceDescent.Prime

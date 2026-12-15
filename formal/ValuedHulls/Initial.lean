import ValuedHulls.Peak

/-! The first allowed coefficient of a determinant is computed column by column.
Zero is permitted at the specified order. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {K : Type*} [Field K]

def Begins (P : K[X]) (n : ℕ) (x : K) :=
  (∀ j < n, P.coeff j = 0) ∧ P.coeff n = x

namespace Begins
variable {P Q : K[X]} {n m : ℕ} {x y : K}

lemma mul (hP : Begins P n x) (hQ : Begins Q m y) :
    Begins (P*Q) (n+m) (x*y) := by
  constructor
  · intro j hj
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    have h : a + b = j := mem_antidiagonal.mp hab
    change P.coeff a * Q.coeff b = 0
    by_cases ha : a < n
    · rw [hP.1 _ ha,zero_mul]
    rw [hQ.1 b (by omega),mul_zero]
  rw [coeff_mul,Finset.sum_eq_single (n,m)]
  · exact congrArg₂ (· * ·) hP.2 hQ.2
  · rintro ⟨a,b⟩ hab e
    have h : a + b = n + m := mem_antidiagonal.mp hab
    have hm : a ≠ n ∨ b ≠ m := by by_contra! he; exact e (Prod.ext he.1 he.2)
    change P.coeff a * Q.coeff b = 0
    by_cases ha : a < n
    · rw [hP.1 _ ha,zero_mul]
    rw [hQ.1 b (by omega),mul_zero]
  simp

lemma one : Begins (1:K[X]) 0 1 := by simp [Begins]

lemma pow (hP : Begins P n x) (k : ℕ) : Begins (P^k) (n*k) (x^k) := by
  induction k with
  | zero => simpa using (one (K:=K))
  | succ k ih => rw [pow_succ,pow_succ,Nat.mul_succ]; exact ih.mul hP

lemma prod {I : Type*} (s : Finset I) {f : I → K[X]} {n : I → ℕ} {x : I → K}
    (h : ∀ i, Begins (f i) (n i) (x i)) :
    Begins (∏ i ∈ s, f i) (∑ i ∈ s, n i) (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (K:=K))
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (h i).mul ih

lemma det {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I K[X]}
    {n : I → ℕ} {A : Matrix I I K} (h : ∀ i j, Begins (M i j) (n j) (A i j)) :
    (M.det).coeff (∑ j, n j) = A.det := by
  rw [Matrix.det_apply',Matrix.det_apply',finset_sum_coeff]
  refine sum_congr rfl ?_
  intro π _
  have e := (prod univ (fun j => h (π j) j)).2
  rw [← map_intCast (Polynomial.C : K →+* K[X]),coeff_C_mul,e]

end Begins

end ValuedHulls

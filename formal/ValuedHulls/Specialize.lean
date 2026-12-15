import ValuedHulls.Peak

/-! Cramer's rule at the lowest possible polynomial coefficient, even if the
constant matrix itself is singular. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {E K Γ : Type*} [Fintype E] [DecidableEq E]
  [Field K] [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ} {n : ℕ}

lemma leading (P Q : K[X]) (h : ∀ j < n, Q.coeff j = 0) :
    (P * Q).coeff n = P.coeff 0 * Q.coeff n := by
  rw [coeff_mul,Finset.sum_eq_single (0,n)]
  · intro i hi he
    obtain ⟨a,b⟩ := i
    have h' : a + b = n := mem_antidiagonal.mp hi
    have hb : b < n := by
      by_contra hn
      exact he (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact mul_eq_zero_of_right _ (h _ hb)
  simp

lemma specialize (M : Matrix E E K[X]) (b : E → K[X])
    (hp : 0 < height ν n M.det) (hd : ∀ j < n, M.det.coeff j = 0)
    (hc : ∀ i, ∀ j < n, (M.cramer b i).coeff j = 0)
    (hv : ∀ i, height ν n (M.cramer b i) ≤ height ν n M.det) :
    ∃ t : E → K, (∀ j, ν (t j) ≤ 1) ∧
      ∀ i, ∑ j, (M i j).coeff 0 * t j = (b i).coeff 0 := by
  let d := M.det.coeff n
  have hne : d ≠ 0 := ν.pos_iff.mp hp
  refine ⟨fun j => (M.cramer b j).coeff n / d,?_,?_⟩
  · intro j
    rw [ν.map_div,div_le_one₀ (show 0 < ν d from hp)]
    exact hv j
  intro i
  have e : ∑ j, M i j * M.cramer b j = M.det * b i :=
    congrFun (Matrix.mulVec_cramer M b) i
  have he := congrArg (fun P : K[X] => P.coeff n) e
  dsimp only at he
  rw [finset_sum_coeff,mul_comm M.det,leading _ _ hd] at he
  simp_rw [fun j => leading (M i j) (M.cramer b j) (hc j)] at he
  simp_rw [← mul_div_assoc]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,he,mul_assoc,show M.det.coeff n * d⁻¹ = 1 from mul_inv_cancel₀ hne,mul_one]

end ValuedHulls

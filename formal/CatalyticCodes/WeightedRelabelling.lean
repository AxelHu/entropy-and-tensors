import CatalyticCodes.GraphRigidity

/-! # Absorbing a nonzero scalar into a local diagonal map -/

open scoped BigOperators
namespace CatalyticCodes.WeightedRelabelling
open GraphCoefficients GraphRigidity

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {X A : V → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- A pointwise nonzero multiplier defines a linear equivalence. -/
noncomputable def diagonalEquiv {X : Type*} (w : X → ℂ) (h : ∀ x, w x ≠ 0) :
    (X → ℂ) ≃ₗ[ℂ] (X → ℂ) where
  toFun f x := w x * f x
  invFun f x := (w x)⁻¹ * f x
  left_inv f := by funext x; simp [h]
  right_inv f := by funext x; simp [h]
  map_add' f g := by funext x; simp [mul_add]
  map_smul' c f := by funext x; simp [mul_left_comm]

/-- A nonzero projective scalar and local nonzero multipliers give
an actual local linear equivalence on any nonempty vertex set. -/
theorem exact_rescaling (e : ∀ i, X i ≃ A i)
    (U : Words X → ℂ) (T : Words A → ℂ)
    (c : ℂ) (hc : c ≠ 0) (w : ∀ i, X i → ℂ) (hw : ∀ i x, w i x ≠ 0)
    (h : ∀ x, U x = c * (∏ i, w i (x i)) * T (fun i => e i (x i))) :
    ∃ L : SiteChange A X, U = productAction L T := by
  classical
  let k : V := Classical.choice inferInstance
  let w' (i : V) (x : X i) := if i = k then c * w i x else w i x
  have hw' i x : w' i x ≠ 0 := by
    by_cases hi : i = k <;> simp [w',hi,hc,hw]
  let L (i : V) := (LinearEquiv.funCongrLeft ℂ ℂ (e i)).trans (diagonalEquiv (w' i) (hw' i))
  refine ⟨L,?_⟩
  funext x
  let a (i : V) := e i (x i)
  have ha : (fun i => (e i).symm (a i)) = x := by funext i; simp [a]
  have hL (i : V) (z : A i → ℂ) (b : X i) :
      L i z b = w' i ((e i).symm ((e i).symm.symm b)) * z ((e i).symm.symm b) := by
    change w' i b * z (e i b) = _
    simp
  conv_rhs => rw [← ha,monomial_action L (fun i => (e i).symm)
    (fun i z => w' i ((e i).symm z)) hL]
  have hprod : (∏ i, w' i (x i)) = c * ∏ i, w i (x i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun i => w i (x i)) (Finset.mem_univ k)]
    simp only [w',if_true]
    rw [mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.ne_of_mem_erase hi]
  simp only [a,Equiv.symm_apply_apply,hprod]
  exact h x

end CatalyticCodes.WeightedRelabelling

#print axioms CatalyticCodes.WeightedRelabelling.exact_rescaling

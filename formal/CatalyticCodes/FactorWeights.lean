import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Removing mixed site multipliers after an orthogonal factor split -/

open scoped BigOperators
namespace CatalyticCodes.FactorWeights

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y : I → Type*} {K : Type*} [Field K]
variable (w : ∀ i, X i → Y i → K)

def prodWeight (x : ∀ i, X i) (y : ∀ i, Y i) : K := ∏ i, w i (x i) (y i)

private lemma prodWeight_update (x₀ : ∀ i, X i) (y₀ : ∀ i, Y i)
    (i : I) (x : X i) (y : Y i) :
    prodWeight w (Function.update x₀ i x) (Function.update y₀ i y) =
      w i x y * ∏ j ∈ Finset.univ.erase i, w j (x₀ j) (y₀ j) := by
  unfold prodWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have ne := Finset.ne_of_mem_erase hj
  rw [Function.update_of_ne ne, Function.update_of_ne ne]

/-- If a product of local weights factors across the two independent
layers globally, each site weight has rank one. The factors are explicit;
only nonzero weights are needed. -/
theorem separate_weights (nz : ∀ i x y, w i x y ≠ 0)
    (x₀ : ∀ i, X i) (y₀ : ∀ i, Y i)
    (u : (∀ i, X i) → K) (v : (∀ i, Y i) → K)
    (factor : ∀ x y, prodWeight w x y = u x * v y) :
    ∀ i x y, w i x y = w i x (y₀ i) * (w i (x₀ i) y / w i (x₀ i) (y₀ i)) := by
  classical
  intro i x y
  let c := ∏ j ∈ Finset.univ.erase i, w j (x₀ j) (y₀ j)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => nz j _ _)
  let x' (a : X i) := Function.update x₀ i a
  let y' (b : Y i) := Function.update y₀ i b
  have h : prodWeight w (x' x) (y' y) * prodWeight w (x' (x₀ i)) (y' (y₀ i)) =
      prodWeight w (x' x) (y' (y₀ i)) * prodWeight w (x' (x₀ i)) (y' y) := by
    simp only [factor]
    ac_rfl
  have hp a b : prodWeight w (x' a) (y' b) = w i a b * c :=
    prodWeight_update w x₀ y₀ i a b
  simp only [hp] at h
  have h' : (w i x y * w i (x₀ i) (y₀ i)) * (c*c) =
      (w i x (y₀ i) * w i (x₀ i) y) * (c*c) := by
    calc
      (w i x y * w i (x₀ i) (y₀ i)) * (c*c) =
        (w i x y * c) * (w i (x₀ i) (y₀ i) * c) := by ac_rfl
      _ = (w i x (y₀ i) * c) * (w i (x₀ i) y * c) := h
      _ = _ := by ac_rfl
  rw [← mul_div_assoc, eq_div_iff (nz i _ _)]
  exact mul_right_cancel₀ (mul_ne_zero hc hc) h'

end CatalyticCodes.FactorWeights

#print axioms CatalyticCodes.FactorWeights.separate_weights

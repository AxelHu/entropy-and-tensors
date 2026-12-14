import LayerCriterion.Jordan
import LayerCriterion.Tensor

/-! A symmetric tensor on the rank-two free module. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

open PiTensorProduct
namespace Jordan

def pair (x y : R × R) (i : Bool) := if i then y else x

def row (x y : R × R) := tprod R (pair x y)

lemma expand (a b : R) (z : R × R) :
    row (a,b) z = a • row (1,0) z + b • row (0,1) z ∧
    row z (a,b) = a • row z (1,0) + b • row z (0,1) := by
  let T : MultilinearMap R (fun _ : Bool => R × R) _ := tprod R
  let e : R × R := (1,0)
  let u : R × R := (0,1)
  have x : a • e + b • u = (a,b) := by simp [e,u]
  have d (i : Bool) :
      T (Function.update (fun _ : Bool => z) i (a,b)) =
      a • T (Function.update (fun _ : Bool => z) i e) +
      b • T (Function.update (fun _ : Bool => z) i u) := by
    rw [← x,T.map_update_add,T.map_update_smul,T.map_update_smul]
  have l (y : R × R) : Function.update (fun _ : Bool => z) false y = pair y z := by
    funext i;cases i <;> simp [pair]
  have r (y : R × R) : Function.update (fun _ : Bool => z) true y = pair z y := by
    funext i;cases i <;> simp [pair]
  exact ⟨by simpa only [l] using d false,by simpa only [r] using d true⟩

def matrix (a b : R) : PiTensorProduct R (fun _ : Bool => R × R) :=
  row (b,a) (1,0) + row (a,0) (0,1)

lemma transposed (a b : R) :
    matrix a b = row (1,0) (b,a) + row (0,1) (a,0) := by
  rw [matrix,(expand b a _).1,(expand a 0 _).1,(expand b a _).2,(expand a 0 _).2,
    zero_smul]
  abel

lemma killed (a b : R) : matrix a b ∈ (corner (side a b)).ker := by
  rw [corner_kernel]
  have U : (a,0) ∈ block a b := subset_span (by simp)
  have V : (b,a) ∈ block a b := subset_span (by simp)
  have van (i : Bool) (x y : R × R) (h : pair x y i ∈ block a b) :
      row x y ∈ port (side a b) i :=
    subset_span ⟨pair x y, (Submodule.Quotient.mk_eq_zero _).mpr h, rfl⟩
  intro i
  cases i
  · exact add_mem (van _ _ _ V) (van _ _ _ U)
  · rw [transposed];exact add_mem (van _ _ _ V) (van _ _ _ U)

lemma detected {a b : R} (hm : m.IsPrime) (h : Incomparable m a b) :
    lift (witness a b m) (matrix a b) ≠ 0 := by
  simp only [matrix,row,map_add,lift.tprod]
  change (detector a b m).mkQ (b*1) + (detector a b m).mkQ (a*0) ≠ 0
  rw [mul_one,mul_zero,map_zero,add_zero,ne_eq,mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact obstruction hm h

end Jordan

end
end LayerCriterion

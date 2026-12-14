import LayerCriterion.Obstruction
import LayerCriterion.Layers

/-! A cyclic-valued, scalar-layer-admissible bilinear form. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

namespace Jordan
variable (a b : R)
abbrev quot (_ : Bool) := (R × R) ⧸ block a b
abbrev side (_ : Bool) := (block a b).mkQ

def witness (m : Ideal R) :
    MultilinearMap R (fun _ : Bool => R × R) (R ⧸ detector a b m) where
  toFun x := (detector a b m).mkQ ((x false).1 * (x true).1)
  map_update_add' := by
    intro d x i u v
    cases i <;> simp [add_mul,mul_add]
  map_update_smul' := by
    intro d x i r u
    cases i <;> simp only [Function.update_self,Function.update_of_ne (by simp : true ≠ false),
      Function.update_of_ne (by simp : false ≠ true), Prod.smul_fst, ← map_smul,smul_eq_mul] <;> congr 1 <;> ac_rfl

variable {a b}
lemma passes (hm : m.IsPrime) (h : Incomparable m a b) :
    Layer (side a b) (witness a b m) := by
  intro r x hx
  have hx' (i : Bool) : r • x i ∈ block a b := by
    have e := hx i
    rwa [side,← map_smul,mkQ_apply,Submodule.Quotient.mk_eq_zero] at e
  change r • (detector a b m).mkQ _ = 0
  rw [← map_smul,mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact local_test hm h r _ _ (hx' false) (hx' true)

end Jordan

end
end LayerCriterion

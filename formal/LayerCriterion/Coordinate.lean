import LayerCriterion.Image

/-! A fibre product witness using only one residue coordinate per slot. -/
namespace LayerCriterion.Profile
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

variable (U : Submodule R (R × R))
abbrev M := (R × R) ⧸ U
abbrev p (_ : Bool) := U.mkQ
variable (m)
abbrev f (k : ∀ u ∈ U, u.1 ∈ m ∧ u.2 ∈ m) :=
  U.liftQ (m.mkQ.comp (LinearMap.fst R R R)) (by
    intro u hu;exact (Submodule.Quotient.mk_eq_zero _).mpr (k u hu).1)
abbrev g (k : ∀ u ∈ U, u.1 ∈ m ∧ u.2 ∈ m) :=
  U.liftQ (m.mkQ.comp (LinearMap.snd R R R)) (by
    intro u hu;exact (Submodule.Quotient.mk_eq_zero _).mpr (k u hu).2)

def link (k : ∀ u ∈ U, u.1 ∈ m ∧ u.2 ∈ m) : Submodule R (M U × M U) where
  carrier := {a | f m U k a.1 = g m U k a.2}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change f m U k (a.1+b.1) = g m U k (a.2+b.2)
    rw [map_add,map_add,ha,hb]
  smul_mem' r a ha := by
    change f m U k (r • a.1) = g m U k (r • a.2)
    rw [map_smul,map_smul,ha]

variable (k : ∀ u ∈ U, u.1 ∈ m ∧ u.2 ∈ m)
abbrev Form := MultilinearMap R (fun _ : Bool => R × R) ↥(link m U k)
def test : Form m U k where
  toFun x := ⟨((x true).2 • U.mkQ (x false), (x false).1 • U.mkQ (x true)), by
    change f m U k ((x true).2 • U.mkQ (x false)) = g m U k ((x false).1 • U.mkQ (x true))
    rw [map_smul,map_smul]
    change (x true).2 • m.mkQ (x false).1 = (x false).1 • m.mkQ (x true).2
    rw [← map_smul,← map_smul,smul_eq_mul,smul_eq_mul,mul_comm]⟩
  map_update_add' := by
    intro d x i u v
    apply Subtype.ext
    apply Prod.ext <;> cases i <;> simp [add_smul,smul_add]
  map_update_smul' := by
    intro d x i a u
    apply Subtype.ext
    apply Prod.ext <;> cases i <;> simp [mul_smul] <;> rw [smul_comm]

def C := (LinearMap.fst R (M U) (M U)).comp (link m U k).subtype
def D := (LinearMap.snd R (M U) (M U)).comp (link m U k).subtype

lemma left : (C m U k).compMultilinearMap (test m U k) ∈ Slot _ (p U) false := by
  intro x hx
  change (x true).2 • U.mkQ (x false) = 0
  rw [show U.mkQ (x false) = 0 from hx,smul_zero]

lemma right : (D m U k).compMultilinearMap (test m U k) ∈ Slot _ (p U) true := by
  intro x hx
  change (x false).1 • U.mkQ (x true) = 0
  rw [show U.mkQ (x true) = 0 from hx,smul_zero]

lemma kills : (corner (p U)).ker ≤ (PiTensorProduct.lift (test m U k)).ker := by
  intro z hz
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  apply Prod.ext
  · have h := (slot_kernel _ _).mp (left m U k) ((corner_kernel _).mp hz false)
    rw [LinearMap.mem_ker] at h
    change (C m U k) (PiTensorProduct.lift (test m U k) z) = 0
    rw [show PiTensorProduct.lift ((C m U k).compMultilinearMap (test m U k)) =
      (C m U k).comp (PiTensorProduct.lift (test m U k)) by
        apply PiTensorProduct.ext;ext x
        simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,PiTensorProduct.lift.tprod]] at h
    exact h
  · have h := (slot_kernel _ _).mp (right m U k) ((corner_kernel _).mp hz true)
    rw [LinearMap.mem_ker] at h
    change (D m U k) (PiTensorProduct.lift (test m U k) z) = 0
    rw [show PiTensorProduct.lift ((D m U k).compMultilinearMap (test m U k)) =
      (D m U k).comp (PiTensorProduct.lift (test m U k)) by
        apply PiTensorProduct.ext;ext x
        simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,PiTensorProduct.lift.tprod]] at h
    exact h

end
end LayerCriterion.Profile

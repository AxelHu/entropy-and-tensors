import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.Module.Submodule.Range

/-! # Intrinsic slice operator algebras under arbitrary invertible changes

Acting on an exterior input space by an invertible change does not affect
a flattening's range. Independently, a change on the chosen site together
with a change on the other interior sites conjugates the one-site
slice-preserving operators. These are linear, not unitary, assertions.
-/

open scoped TensorProduct
namespace CatalyticCodes.TensorCovariance

variable {K E E' W W' V V' R R' : Type*} [Field K]
variable [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
variable [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
variable [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
variable [AddCommGroup R] [Module K R] [AddCommGroup R'] [Module K R']

theorem range_transport (F : E →ₗ[K] W) (inside : W ≃ₗ[K] W') (outside : E' ≃ₗ[K] E) :
    LinearMap.range (inside.toLinearMap.comp (F.comp outside.toLinearMap)) =
      (LinearMap.range F).map inside.toLinearMap := by
  rw [LinearMap.range_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr outside.surjective, Submodule.map_top]

def act (X : Type*) [AddCommGroup X] [Module K X] (A : V →ₗ[K] V) :=
  TensorProduct.map A (LinearMap.id : X →ₗ[K] X)

def preserves (S : Submodule K (V ⊗[K] R)) (A : V →ₗ[K] V) : Prop :=
  ∀ x ∈ S, act R A x ∈ S

def conjugate (e : V ≃ₗ[K] V') (A : V →ₗ[K] V) : V' →ₗ[K] V' :=
  e.toLinearMap.comp (A.comp e.symm.toLinearMap)

theorem act_naturality (e : V ≃ₗ[K] V') (r : R ≃ₗ[K] R') (A : V →ₗ[K] V) :
    (TensorProduct.congr e r).toLinearMap.comp (act R A) =
      (act R' (conjugate e A)).comp (TensorProduct.congr e r).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  simp [act, conjugate]

theorem preserves_transport (e : V ≃ₗ[K] V') (r : R ≃ₗ[K] R')
    (S : Submodule K (V ⊗[K] R)) (A : V →ₗ[K] V) :
    preserves (S.map (TensorProduct.congr e r).toLinearMap) (conjugate e A) ↔
    preserves S A := by
  let C := TensorProduct.congr e r
  have comm (x : V ⊗[K] R) : C (act R A x) = act R' (conjugate e A) (C x) :=
    LinearMap.congr_fun (act_naturality e r A) x
  constructor
  · intro h x hx
    obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp (h (C x) (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
    have hy' : y = act R A x := C.injective (he.trans (comm x).symm)
    rwa [← hy']
  · rintro h _ ⟨x,hx,rfl⟩
    exact Submodule.mem_map.mpr ⟨_, h x hx, comm x⟩

/-- At any bipartite cut, the intrinsic single-site preserving algebra
is transported by conjugation under arbitrary invertible input and local
output changes. All other interior sites may be grouped into R. -/
theorem flattening_operator_covariance (F : E →ₗ[K] V ⊗[K] R)
    (outside : E' ≃ₗ[K] E) (site : V ≃ₗ[K] V') (other : R ≃ₗ[K] R')
    (A : V →ₗ[K] V) :
    preserves
      (LinearMap.range ((TensorProduct.congr site other).toLinearMap.comp
        (F.comp outside.toLinearMap))) (conjugate site A) ↔
      preserves (LinearMap.range F) A := by
  rw [range_transport]
  exact preserves_transport site other _ A

/-- A contraction on the second leg, with a functional on all other
interior sites. -/
def contract (φ : R →ₗ[K] K) : (V ⊗[K] R) →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (TensorProduct.map LinearMap.id φ)

theorem contract_act (φ : R →ₗ[K] K) (A : V →ₗ[K] V) :
    (contract φ).comp (act R A) = A.comp (contract φ) := by
  apply TensorProduct.ext'
  intro a b
  simp [contract, act]

/-- The span of all one-site contractions of a slice. -/
def localSupport (S : Submodule K (V ⊗[K] R)) : Submodule K V :=
  Submodule.span K {v | ∃ s : S, ∃ φ : R →ₗ[K] K, contract φ s.val = v}

def restrictSite (S : Submodule K (V ⊗[K] R)) :
    (V →ₗ[K] V) →ₗ[K] (S →ₗ[K] V ⊗[K] R) where
  toFun A := (A.rTensor R).comp S.subtype
  map_add' A B := by ext x; simp [LinearMap.rTensor_add]
  map_smul' c A := by ext x; simp [LinearMap.rTensor_smul]

/-- A one-site operator is determined by its action on a slice with full
one-site support; restriction is a faithful linear map. -/
theorem restrictSite_injective (S : Submodule K (V ⊗[K] R))
    (hfull : localSupport S = ⊤) : Function.Injective (restrictSite S) := by
  intro A B hAB
  have hker : localSupport S ≤ (A - B).ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨s, φ, rfl⟩
    have hh : act R A s.val = act R B s.val := LinearMap.congr_fun hAB s
    have hA : contract φ (act R A s.val) = A (contract φ s.val) :=
      LinearMap.congr_fun (contract_act φ A) s.val
    have hB : contract φ (act R B s.val) = B (contract φ s.val) :=
      LinearMap.congr_fun (contract_act φ B) s.val
    exact sub_eq_zero.mpr (hA.symm.trans ((congrArg (contract φ) hh).trans hB))
  rw [hfull, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hker
  exact hker

end CatalyticCodes.TensorCovariance

#print axioms CatalyticCodes.TensorCovariance.flattening_operator_covariance
#print axioms CatalyticCodes.TensorCovariance.restrictSite_injective

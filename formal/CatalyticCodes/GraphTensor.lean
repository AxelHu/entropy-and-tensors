import CatalyticCodes.GraphWeights
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # The tensor-product model of normalized graph coefficients -/

open scoped BigOperators TensorProduct
namespace CatalyticCodes.GraphTensor

open ClosedStar GraphCoefficients CoordinateAction GraphIsometry GraphRigidity
open Module

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (A : V → Type*) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

noncomputable def wordBasis : Basis (Words A) ℂ (⨂[ℂ] i, A i → ℂ) :=
  Basis.piTensorProduct fun i => Pi.basisFun ℂ (A i)

noncomputable def coordinates : (⨂[ℂ] i, A i → ℂ) ≃ₗ[ℂ] (Words A → ℂ) :=
  (wordBasis A).equivFun

omit [DecidableEq V] in
private theorem coordinates_basis (x : Words A) :
    coordinates A (wordBasis A x) = Pi.single x 1 := by
  ext a
  simp [coordinates, Pi.single_apply, eq_comm]

omit [DecidableEq V] [∀ i, DecidableEq (A i)] in
private theorem coordinates_pure (u : ∀ i, A i → ℂ) (w : Words A) :
    coordinates A (PiTensorProduct.tprod ℂ u) w = ∏ i, u i (w i) := by
  unfold coordinates wordBasis
  rw [Basis.equivFun_apply, Basis.piTensorProduct_repr_tprod_apply]
  simp

variable {A} {B : V → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

omit [∀ i, DecidableEq (B i)] in
/-- The coordinate action used for rigidity is the action of genuine
local linear maps on the iterated tensor product. -/
theorem action_coordinates (L : SiteChange A B) (t : ⨂[ℂ] i, A i → ℂ) :
    coordinates B (PiTensorProduct.congr L t) = productAction L (coordinates A t) := by
  let f := (coordinates B).toLinearMap.comp (PiTensorProduct.congr L).toLinearMap
  let g := ((kernel (fun i => (L i).toLinearMap.toMatrix')).mulVecLin).comp
    (coordinates A).toLinearMap
  have hf : f = g := by
    apply (wordBasis A).ext
    intro x
    funext y
    change coordinates B (PiTensorProduct.congr L (wordBasis A x)) y =
      productAction L (coordinates A (wordBasis A x)) y
    rw [coordinates_basis]
    unfold productAction
    rw [Matrix.mulVec_single_one]
    unfold wordBasis
    rw [Basis.piTensorProduct_apply, PiTensorProduct.congr_tprod, coordinates_pure]
    simp only [Matrix.col_apply, kernel_apply, LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, Pi.basisFun_apply]
  exact LinearMap.congr_fun hf t

variable {G : SimpleGraph V} [DecidableRel G.Adj] [∀ i, Fintype (G.neighborSet i)]
variable [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]

noncomputable def state (S : System G A) : ⨂[ℂ] i, A i → ℂ :=
  (coordinates A).symm (normalized S)

/-- Exact tensor-product formulation of existence of local equivalence:
the graph states are locally invertibly equivalent iff the pairing
systems are isometric. -/
theorem tensor_rigidity (S : System G A) (T : System G B)
    (girth : 5 ≤ G.egirth) (degree : ∀ j, 2 ≤ G.degree j) :
    (∃ L : SiteChange A B, PiTensorProduct.congr L (state S) = state T) ↔
      ∃ f : ∀ i, A i ≃+ B i, Isometry S T f := by
  rw [← normalized_rigidity S T girth degree]
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨L,?_⟩
    have h := congrArg (coordinates B) hL
    rw [action_coordinates] at h
    simpa [state] using h.symm
  · rintro ⟨L,hL⟩
    refine ⟨L,(coordinates B).injective ?_⟩
    rw [action_coordinates]
    simpa [state] using hL.symm

/-- Every equivalence of the actual normalized graph tensors consists of
the additive isometry followed by translations, characters and nonzero
local scalars, with no other local matrix degrees of freedom. -/
theorem tensor_equivalence_gauge (S : System G A) (T : System G B)
    (girth : 5 ≤ G.egirth) (degree : ∀ j, 2 ≤ G.degree j) (L : SiteChange A B)
    (hL : PiTensorProduct.congr L (state S) = state T) :
    ∃ (e : ∀ j, A j ≃+ B j) (t : Words B) (χ : ∀ j, AddChar (A j) ℂ) (c : V → ℂ),
      Isometry S T e ∧ (∀ j, c j ≠ 0) ∧
        ∀ j g a, L j g (e j a + t j) = c j * χ j a * g a := by
  have h := congrArg (coordinates B) hL
  rw [action_coordinates] at h
  have hn : normalized T = productAction L (normalized S) := by simpa [state] using h.symm
  have ha := (normalized_action_iff S T L).mp hn
  obtain ⟨f,κ,e,hnz,hw,he,ei⟩ := recover S T girth degree L ha
  have hm (w : Words A) :
      T.amplitude (fun j => f j (w j)) = (∏ j, κ j (w j)) * S.amplitude w := by
    rw [ha,monomial_action L f κ hw]
  obtain ⟨χ,hχ⟩ := GraphWeights.recover_weights S T girth f e he κ hnz hm
  refine ⟨e,fun j => f j 0,χ,fun j => κ j 0,ei,fun j => hnz j 0,fun j g a => ?_⟩
  rw [he j a,sub_add_cancel,hw,(f j).symm_apply_apply,hχ j a]

end CatalyticCodes.GraphTensor

#print axioms CatalyticCodes.GraphTensor.action_coordinates
#print axioms CatalyticCodes.GraphTensor.tensor_rigidity

#print axioms CatalyticCodes.GraphTensor.tensor_equivalence_gauge

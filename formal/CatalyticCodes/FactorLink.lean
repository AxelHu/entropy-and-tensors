import CatalyticCodes.CutFaithful
import CatalyticCodes.FactorAxes
import CatalyticCodes.GroupedAction

/-! # Intrinsic graph diagonals give product eigenbases at an arbitrary site -/

open scoped BigOperators TensorProduct
namespace CatalyticCodes.FactorLink
open ClosedStar GraphCoefficients GraphIsometry GraphRigidity GraphCovariance
open CoordinateAction FactorCut FactorAxes GroupedAction BoxIntersection Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] [∀ i, Fintype (G.neighborSet i)]
variable {A : V → Type*} [∀ i, Fintype (A i)] [∀ i, AddCommGroup (A i)]
variable [∀ i, DecidableEq (A i)]
variable {X Y : V → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]

abbrev Both := fun i => X i × Y i

private lemma matrixInverse {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (L : (P → ℂ) ≃ₗ[ℂ] (Q → ℂ)) :
    L.symm.toLinearMap.toMatrix' * L.toLinearMap.toMatrix' = 1 := by
  rw [← LinearMap.toMatrix'_comp]
  simp

private noncomputable def conj {M N : Type*} (L : (M → ℂ) ≃ₗ[ℂ] (N → ℂ))
    (A : Module.End ℂ (M → ℂ)) : Module.End ℂ (N → ℂ) :=
  L.toLinearMap.comp (A.comp L.symm.toLinearMap)

private lemma conj_symm {M N : Type*} (L : (M → ℂ) ≃ₗ[ℂ] (N → ℂ))
    (E : Module.End ℂ (N → ℂ)) : conj L (conj L.symm E) = E := by
  ext x
  simp [conj]

private lemma conj_apply {M N : Type*} (L : (M → ℂ) ≃ₗ[ℂ] (N → ℂ))
    (D : Module.End ℂ (M → ℂ)) (x : M → ℂ) : conj L D (L x) = L (D x) := by
  simp [conj]

theorem diagonal_conjugate (S : System G A)
    (girth : 5 ≤ G.egirth) (degree : ∀ i, 2 ≤ G.degree i)
    (U : Words X → ℂ) (W : Words Y → ℂ)
    (L : SiteChange (Both (X := X) (Y := Y)) A)
    (hL : S.amplitude = productAction L (group U W))
    (i : V) (j : G.neighborSet i) (D : Module.End ℂ ((X j.val × Y j.val) → ℂ)) :
    D ∈ sitePreservers G i j (group U W) ↔
      ∀ x y, x ≠ y → (conj (L j.val) D).toMatrix' x y = 0 := by
  classical
  let F (k : V) := (L k).toLinearMap.toMatrix'
  let H (k : V) := (L k).symm.toLinearMap.toMatrix'
  have hF k : H k * F k = 1 := matrixInverse (L k)
  have hH k : F k * H k = 1 := matrixInverse (L k).symm
  let E := (conj (L j.val) D).toMatrix'
  have hc : H j.val * E * F j.val = D.toMatrix' := by
    unfold E conj
    simp only [LinearMap.toMatrix'_comp]
    change H j.val * (F j.val * (D.toMatrix' * H j.val)) * F j.val = _
    rw [← Matrix.mul_assoc (H j.val),hF,Matrix.one_mul,Matrix.mul_assoc D.toMatrix',hF,Matrix.mul_one]
  rw [mem_sitePreservers,← intrinsic_global G i S girth degree j E]
  have h := preserves_global_change G i F H hF hH (group U W) S.amplitude hL j E
  rw [hc] at h
  exact h.symm

private theorem id_mem {C : V → Type*} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (i : V) (j : G.neighborSet i) (c : Words C → ℂ) :
    LinearMap.id ∈ sitePreservers G i j c := by
  unfold sitePreservers
  rw [SiteFactor.mem_preservers]
  intro g hg
  simpa only [TensorCovariance.act, TensorProduct.map_id, LinearMap.id_apply] using hg

private theorem matrix_diagonal_iff {Z : Type*} [Fintype Z] [DecidableEq Z]
    (E : Module.End ℂ (Z → ℂ)) :
    (∀ x y, x ≠ y → E.toMatrix' x y = 0) ↔
      ∃ d : Z → ℂ, ∀ x z, E x z = d z * x z := by
  constructor
  · intro h
    let d (z : Z) := E.toMatrix' z z
    have hm : E.toMatrix' = Matrix.diagonal d := by
      ext x y
      by_cases he : x = y
      · subst y; simp [d]
      · rw [Matrix.diagonal_apply_ne _ he]
        exact h _ _ he
    refine ⟨d,fun x z => ?_⟩
    rw [← congrFun (LinearMap.toMatrix'_mulVec E x) z,hm,Matrix.mulVec_diagonal]
  · rintro ⟨d,h⟩ x y hxy
    rw [LinearMap.toMatrix'_apply,h]
    simp [hxy]

private theorem diagonal_iff_pointwise {M N : Type*} [Fintype N] [DecidableEq N]
    (L : (M → ℂ) ≃ₗ[ℂ] (N → ℂ)) (D : Module.End ℂ (M → ℂ)) :
    (∀ x y, x ≠ y → (conj L D).toMatrix' x y = 0) ↔
      ∃ d : N → ℂ, ∀ x z, L (D x) z = d z * L x z := by
  rw [matrix_diagonal_iff]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,fun x z => (congrFun (conj_apply L D x) z).symm.trans (h (L x) z)⟩
  · rintro ⟨d,h⟩
    refine ⟨d,fun x z => ?_⟩
    obtain ⟨y,rfl⟩ := L.surjective x
    rw [conj_apply,h]

set_option maxHeartbeats 450000 in
/-- The conditional input is precisely the grouped-preserver theorem at
this cut. The output is the product basis and monomial relabelling for
the original local change, without a unitary assumption. -/
theorem local_factor_axes (S : System G A) (girth : 5 ≤ G.egirth)
    (degree : ∀ i, 2 ≤ G.degree i) (U : Words X → ℂ) (W : Words Y → ℂ)
    (L : SiteChange (Both (X := X) (Y := Y)) A)
    (hL : S.amplitude = productAction L (group U W))
    (i : V) (j : G.neighborSet i)
    [Nonempty (X j.val)] [Nonempty (Y j.val)]
    (hBox : ∀ D : Module.End ℂ ((X j.val × Y j.val) → ℂ),
      D ∈ sitePreservers G i j (group U W) ↔
      ∃ p ∈ Box (sitePreservers G i j U) (sitePreservers G i j W),
        ∀ t, D (binary _ _ t) = binary _ _ (operator p t)) :
    ∃ (I : Set (X j.val → ℂ)) (J : Set (Y j.val → ℂ))
      (a : Basis I ℂ (X j.val → ℂ)) (b : Basis J ℂ (Y j.val → ℂ))
      (f : (I × J) ≃ A j.val) (κ : I × J → ℂ), (∀ z, κ z ≠ 0) ∧
        ∀ k z, L j.val (binary _ _ (a k.1 ⊗ₜ[ℂ] b k.2)) z =
          κ k * MonomialAxis.axis (f k) z := by
  classical
  let bin := binary (X j.val) (Y j.val)
  let T := bin.trans (L j.val)
  let P := sitePreservers G i j U
  let Q := sitePreservers G i j W
  have graphDiag (D : Module.End ℂ ((X j.val × Y j.val) → ℂ)) :
      D ∈ sitePreservers G i j (group U W) ↔ ∃ d : A j.val → ℂ, ∀ x z,
        L j.val (D x) z = d z * L j.val x z := by
    exact (diagonal_conjugate S girth degree U W L hL i j D).trans
      (diagonal_iff_pointwise (L j.val) D)
  have fromB (p) (hp : p ∈ Box P Q) : ∃ d : A j.val → ℂ, ∀ t z,
      T (operator p t) z = d z * T t z := by
    let D := bin.toLinearMap.comp ((operator p).comp bin.symm.toLinearMap)
    have hD t : D (bin t) = bin (operator p t) := by simp [D]
    have hD' := (hBox D).mpr ⟨p,hp,hD⟩
    obtain ⟨d,hd⟩ := (graphDiag D).mp hD'
    refine ⟨d,fun t z => ?_⟩
    change L j.val (bin (operator p t)) z = d z * L j.val (bin t) z
    rw [← hD,hd]
  have onto (d : A j.val → ℂ) : ∃ p ∈ Box P Q, ∀ t z,
      T (operator p t) z = d z * T t z := by
    let E := (Matrix.diagonal d).mulVecLin
    let D := conj (L j.val).symm E
    have hD (x : (X j.val × Y j.val) → ℂ) (z : A j.val) :
        L j.val (D x) z = d z * L j.val x z := by
      change L j.val ((L j.val).symm (E (L j.val x))) z = _
      rw [LinearEquiv.apply_symm_apply,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]
    obtain ⟨p,hp,he⟩ := (hBox D).mp ((graphDiag D).mpr ⟨d,hD⟩)
    refine ⟨p,hp,fun t z => ?_⟩
    change L j.val (bin (operator p t)) z = d z * L j.val (bin t) z
    rw [← he,hD]
  have hφ : ∃ (φ : (Y j.val → ℂ) →ₗ[ℂ] ℂ) (y : Y j.val → ℂ), φ y = 1 :=
    ⟨LinearMap.proj (Classical.choice inferInstance), (fun _ => 1),rfl⟩
  have hψ : ∃ (ψ : (X j.val → ℂ) →ₗ[ℂ] ℂ) (x : X j.val → ℂ), ψ x = 1 :=
    ⟨LinearMap.proj (Classical.choice inferInstance), (fun _ => 1),rfl⟩
  obtain ⟨φ,y,hy⟩ := hφ
  obtain ⟨ψ,x,hx⟩ := hψ
  obtain ⟨I,J,a,b,f,κ,hκ,hf⟩ := product_axes T P Q (id_mem i j U) (id_mem i j W) φ y hy ψ x hx fromB onto
  refine ⟨I,J,a,b,f,κ,hκ,fun k z => ?_⟩
  exact hf k z

end CatalyticCodes.FactorLink

#print axioms CatalyticCodes.FactorLink.local_factor_axes

import CatalyticCodes.JointAxes
import CatalyticCodes.RestrictionTensor
import CatalyticCodes.MonomialAxis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Product eigenbases from a grouped intrinsic diagonal

The entire tensor product of two local preserving algebras becomes the
whole diagonal in a given global basis. The two one-factor algebras
therefore supply joint eigenbases. In their product basis the given
identification is necessarily monomial.
-/

open scoped TensorProduct
namespace CatalyticCodes.FactorAxes

open Module BoxIntersection TensorCovariance JointAxes

variable {K X Y Z : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
variable [FiniteDimensional K X] [FiniteDimensional K Y] [Fintype Z]

abbrev EndTensor := (Module.End K X) ⊗[K] (Module.End K Y)

noncomputable def operator (p : EndTensor (K := K) (X := X) (Y := Y)) :
    Module.End K (X ⊗[K] Y) :=
  homTensorHomEquiv K X Y X Y p

@[simp] theorem operator_tmul (a : Module.End K X) (b : Module.End K Y) :
    operator (a ⊗ₜ[K] b) = TensorProduct.map a b := by
  simp [operator]

@[simp] theorem operator_add (a b : EndTensor (K := K) (X := X) (Y := Y)) :
    operator (a+b) = operator a + operator b := by simp [operator]

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
private theorem box_tmul {P : Submodule K (Module.End K X)} {Q : Submodule K (Module.End K Y)}
    {a : Module.End K X} {b : Module.End K Y} (ha : a ∈ P) (hb : b ∈ Q) :
    a ⊗ₜ[K] b ∈ Box P Q := ⟨(⟨a,ha⟩ : P) ⊗ₜ[K] (⟨b,hb⟩ : Q),rfl⟩

private theorem diagonal_basis (L : (X ⊗[K] Y) ≃ₗ[K] (Z → K))
    (p : EndTensor (K := K) (X := X) (Y := Y)) (d : Z → K)
    (h : ∀ t z, L (operator p t) z = d z * L t z) :
    let b := (Pi.basisFun K Z).map L.symm
    ∀ z, operator p (b z) = d z • b z := by
  classical
  dsimp only
  intro z
  apply L.injective
  funext x
  rw [h]
  simp only [Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hh : x = z
  · subst x; rfl
  · simp [hh]

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
private theorem commute_switch (D : Module.End K Y) (t : X ⊗[K] Y) :
    act X D (TensorProduct.comm K X Y t) =
      TensorProduct.comm K X Y (TensorProduct.map (LinearMap.id : Module.End K X) D t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [act]
  | add a b ha hb => simp [ha,hb]

private theorem operator_eigen {P : Submodule K (Module.End K X)} {Q : Submodule K (Module.End K Y)}
    {U W : Type*} (b : Basis U K X) (c : Basis W K Y)
    (hb : ∀ a : P, ∀ u, ∃ r : K, a.val (b u) = r • b u)
    (hc : ∀ a : Q, ∀ w, ∃ r : K, a.val (c w) = r • c w)
    (p : EndTensor (K := K) (X := X) (Y := Y)) (hp : p ∈ Box P Q) (k : U × W) :
    ∃ r : K, operator p (b.tensorProduct c k) = r • b.tensorProduct c k := by
  obtain ⟨r,rfl⟩ := hp
  induction r using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp [operator]⟩
  | tmul x y =>
    obtain ⟨u,hu⟩ := hb x k.1
    obtain ⟨v,hv⟩ := hc y k.2
    refine ⟨u*v,?_⟩
    simp only [TensorProduct.mapIncl,TensorProduct.map_tmul,Submodule.subtype_apply,
      Basis.tensorProduct_apply']
    rw [operator_tmul,TensorProduct.map_tmul,hu,hv,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
      smul_smul,mul_comm]
    exact (TensorProduct.smul_tmul' _ _ _).symm
  | add a b ha hb =>
    obtain ⟨r,hr⟩ := ha
    obtain ⟨s,hs⟩ := hb
    refine ⟨r+s,?_⟩
    simp only [map_add,operator_add,LinearMap.add_apply,hr,hs,add_smul]

/-- Assuming both one-factor algebras contain the identity, an
identification taking their entire tensor product onto the full
diagonal must send a product basis to the target coordinate axes. -/
theorem product_axes (L : (X ⊗[K] Y) ≃ₗ[K] (Z → K))
    (P : Submodule K (Module.End K X)) (Q : Submodule K (Module.End K Y))
    (hP : LinearMap.id ∈ P) (hQ : LinearMap.id ∈ Q)
    (φ : Y →ₗ[K] K) (y : Y) (hy : φ y = 1)
    (ψ : X →ₗ[K] K) (x : X) (hx : ψ x = 1)
    (fromBox : ∀ p ∈ Box P Q, ∃ d : Z → K, ∀ t z,
      L (operator p t) z = d z * L t z)
    (ontoDiag : ∀ d : Z → K, ∃ p ∈ Box P Q, ∀ t z,
      L (operator p t) z = d z * L t z) :
    ∃ (U : Set X) (W : Set Y) (a : Basis U K X) (b : Basis W K Y)
      (f : (U × W) ≃ Z) (κ : (U × W) → K), (∀ k, κ k ≠ 0) ∧
        ∀ k z, L (a k.1 ⊗ₜ[K] b k.2) z = κ k * MonomialAxis.axis (f k) z := by
  classical
  let e := (Pi.basisFun K Z).map L.symm
  have left (D : P) : ∃ d : Z → K, ∀ z, act Y D.val (e z) = d z • e z := by
    obtain ⟨d,hd⟩ := fromBox (D.val ⊗ₜ[K] LinearMap.id) (box_tmul D.property hQ)
    refine ⟨d,?_⟩
    simpa [act] using diagonal_basis L (D.val ⊗ₜ[K] LinearMap.id) d hd
  have right (D : Q) : ∃ d : Z → K, ∀ z,
      act X D.val ((e.map (TensorProduct.comm K X Y)) z) =
        d z • ((e.map (TensorProduct.comm K X Y)) z) := by
    obtain ⟨d,hd⟩ := fromBox (LinearMap.id ⊗ₜ[K] D.val) (box_tmul hP D.property)
    refine ⟨d,fun z => ?_⟩
    rw [Basis.map_apply,commute_switch]
    have hh := diagonal_basis L (LinearMap.id ⊗ₜ[K] D.val) d hd z
    rw [operator_tmul] at hh
    change (TensorProduct.map LinearMap.id D.val) (e z) = d z • e z at hh
    rw [Basis.map_apply]
    change TensorProduct.comm K X Y ((TensorProduct.map LinearMap.id D.val) (e z)) =
      d z • TensorProduct.comm K X Y (e z)
    rw [hh,map_smul]
  choose a ha using left
  choose b hb using right
  obtain ⟨U,u,hu⟩ := factor_joint_basis e (fun D : P => D.val) a ha φ y hy
  obtain ⟨W,w,hw⟩ := factor_joint_basis (e.map (TensorProduct.comm K X Y))
    (fun D : Q => D.val) b hb ψ x hx
  letI : Finite U := Module.Finite.finite_basis u
  letI : Finite W := Module.Finite.finite_basis w
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite W
  let C := (u.tensorProduct w).equivFun
  let T : (U × W → K) ≃ₗ[K] (Z → K) := C.symm.trans L
  have hT (d : Z → K) : ∃ c : U × W → K, ∀ f z,
      d z * T f z = T (fun k => c k * f k) z := by
    obtain ⟨p,hp,hpz⟩ := ontoDiag d
    choose c hc using operator_eigen u w hu hw p hp
    refine ⟨c,fun f z => ?_⟩
    have hh : (operator p).comp C.symm.toLinearMap =
        C.symm.toLinearMap.comp (Matrix.diagonal c).mulVecLin := by
      apply ((u.tensorProduct w).map C).ext
      intro k
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.map_apply,
        LinearEquiv.symm_apply_apply, hc, Matrix.mulVecLin_apply]
      have hd : (Matrix.diagonal c).mulVec (C ((u.tensorProduct w) k)) =
          c k • C ((u.tensorProduct w) k) := by
        funext v
        rw [Matrix.mulVec_diagonal]
        simp only [Pi.smul_apply, smul_eq_mul]
        change c v * (u.tensorProduct w).equivFun ((u.tensorProduct w) k) v =
          c k * (u.tensorProduct w).equivFun ((u.tensorProduct w) k) v
        simp only [Basis.equivFun_self]
        by_cases h : k = v <;> simp [h]
      rw [hd,map_smul,LinearEquiv.symm_apply_apply]
    change d z * L (C.symm f) z = L (C.symm (fun k => c k * f k)) z
    rw [← hpz]
    have h := LinearMap.congr_fun hh f
    change operator p (C.symm f) = C.symm ((Matrix.diagonal c).mulVec f) at h
    rw [h]
    exact congrArg (fun q => L (C.symm q) z) (funext (fun k => Matrix.mulVec_diagonal _ _ k))
  obtain ⟨f,κ,hκ,hf⟩ := MonomialAxis.normalizer T hT
  refine ⟨U,W,u,w,f,κ,hκ,fun k z => ?_⟩
  have h := hf (C ((u.tensorProduct w) k)) z
  change L (C.symm (C ((u.tensorProduct w) k))) z =
    κ (f.symm z) * C ((u.tensorProduct w) k) (f.symm z) at h
  rw [LinearEquiv.symm_apply_apply] at h
  rw [← Basis.tensorProduct_apply' u w k]
  rw [h]
  change κ (f.symm z) * (u.tensorProduct w).equivFun ((u.tensorProduct w) k) (f.symm z) =
    κ k * MonomialAxis.axis (f k) z
  rw [Basis.equivFun_self]
  by_cases hk : f k = z
  · subst z; simp [MonomialAxis.axis]
  · have hk' : k ≠ f.symm z := fun he => hk (by rw [he, f.apply_symm_apply])
    simp [hk', MonomialAxis.axis, hk]

end CatalyticCodes.FactorAxes

#print axioms CatalyticCodes.FactorAxes.product_axes

import SimilarityDimension.Skew

/-! Complexification in an orthonormal frame, with a nonzero eigenspace for every nonzero tangent. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

open Matrix
abbrev ComplexFrame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Axes E → ℂ

def cMatrix (X : Op E) : Matrix (Axes E) (Axes E) ℂ :=
  (LinearMap.toMatrixAlgEquiv (stdOrthonormalBasis ℝ E).toBasis X.toLinearMap).map
    Complex.ofRealHom

def extend : Op E →ₐ[ℝ] Module.End ℂ (ComplexFrame E) where
  toFun X := Matrix.toLinAlgEquiv' (cMatrix X)
  map_zero' := by
    change Matrix.toLinAlgEquiv' ((LinearMap.toMatrixAlgEquiv _ 0).map _) = _
    simp
  map_one' := by
    change Matrix.toLinAlgEquiv' ((LinearMap.toMatrixAlgEquiv _ 1).map _) = _
    rw [map_one,Matrix.map_one _ (map_zero _) (map_one _),map_one]
  map_add' X Y := by
    change Matrix.toLinAlgEquiv' ((LinearMap.toMatrixAlgEquiv _
      (X.toLinearMap+Y.toLinearMap)).map _) = _
    rw [map_add,Matrix.map_add _ (map_add Complex.ofRealHom), map_add]
    rfl
  map_mul' X Y := by
    change Matrix.toLinAlgEquiv' ((LinearMap.toMatrixAlgEquiv _
      (X.toLinearMap*Y.toLinearMap)).map _) = _
    rw [map_mul,Matrix.map_mul,map_mul]
    rfl
  commutes' c := by
    change Matrix.toLinAlgEquiv' ((LinearMap.toMatrixAlgEquiv _
      (algebraMap ℝ (Module.End ℝ E) c)).map _) = _
    have jm {B : Type} [Semiring B] [Algebra ℝ B] :
        algebraMap ℝ B c = c • (1:B) := by rw [Algebra.smul_def,mul_one]
    rw [AlgEquiv.commutes,jm,jm,Matrix.map_smul _ c (fun a => by simp [Complex.real_smul]),
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact (congrArg Matrix.toLinAlgEquiv'
      (Complex.coe_smul c (1:Matrix (Axes E) (Axes E) ℂ)).symm).trans
        ((map_smul Matrix.toLinAlgEquiv' (c:ℂ) 1).trans
          ((congrArg ((c:ℂ) • ·) (map_one Matrix.toLinAlgEquiv')).trans (Complex.coe_smul c (1:Module.End ℂ (ComplexFrame E)))))

lemma complex_action (X : Op E) (z : ComplexFrame E) :
    extend X z = cMatrix X *ᵥ z := rfl

lemma Jet.eigen (h : Jet K X) (hn : X ≠ 0) :
    ∃ (c : ℂ) (v : ComplexFrame E), c ≠ 0 ∧ v ≠ 0 ∧ extend X v = c • v := by
  have hs : (cMatrix X)ᴴ = -(cMatrix X) := by
    let B := stdOrthonormalBasis ℝ E
    have ht := LinearMap.toMatrix_adjoint B B X.toLinearMap
    rw [h.skew_linear,map_neg] at ht
    ext i j
    have hh := congrArg (fun M => M i j) ht
    simp only [conjTranspose_apply,star_trivial,neg_apply] at hh
    rw [conjTranspose_apply,neg_apply]
    change star ((LinearMap.toMatrix B.toBasis B.toBasis X.toLinearMap j i : ℝ):ℂ) =
      -((LinearMap.toMatrix B.toBasis B.toBasis X.toLinearMap i j : ℝ):ℂ)
    rw [←hh]
    simp
  have hm : (Complex.I • cMatrix X).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_smul,hs]
    simp only [Complex.star_def,Complex.conj_I,neg_smul,smul_neg]
    exact _root_.neg_neg _
  have hne : Complex.I • cMatrix X ≠ 0 := by
    apply smul_ne_zero Complex.I_ne_zero
    intro hz
    apply hn
    have ht : LinearMap.toMatrixAlgEquiv (stdOrthonormalBasis ℝ E).toBasis
        X.toLinearMap = 0 := by
      ext i j
      exact Complex.ofReal_eq_zero.mp (congrArg (fun M => M i j) hz)
    exact congrArg (fun Z : Module.End ℝ E => LinearMap.toContinuousLinearMap Z)
      ((map_eq_zero_iff _ (LinearMap.toMatrixAlgEquiv _).injective).mp ht)
  obtain ⟨v,c,hc,hv,he⟩ := hm.exists_eigenvector_of_ne_zero hne
  rw [Matrix.smul_mulVec] at he
  refine ⟨Complex.I⁻¹ * c,v,mul_ne_zero (inv_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hc),hv,?_⟩
  rw [complex_action,SemigroupAction.mul_smul,Complex.coe_smul]
  exact (inv_smul_smul₀ Complex.I_ne_zero (cMatrix X *ᵥ v)).symm.trans
    (congrArg (Complex.I⁻¹ • ·) he)

end SimilarityDimension

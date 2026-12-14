import CatalyticCodes.GroupedAction
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Orthogonality and normalization of recovered product bases -/

open scoped BigOperators TensorProduct Matrix
namespace CatalyticCodes.UnitaryAxes
open Module FactorCut

variable {M N Z I J : Type*} [Fintype M] [Fintype N] [Fintype Z]

/-- Hermitian pairing in computational coordinates. -/
noncomputable def hdot {A : Type*} [Fintype A] (x y : A → ℂ) : ℂ :=
  ∑ i, star (x i) * y i

def IsUnitary (L : (M → ℂ) ≃ₗ[ℂ] (N → ℂ)) : Prop :=
  ∀ x y, hdot (L x) (L y) = hdot x y

noncomputable def normSquared {A : Type*} [Fintype A] (x : A → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

theorem hdot_self {A : Type*} [Fintype A] (x : A → ℂ) :
    hdot x x = (normSquared x : ℂ) := by
  simp only [hdot, normSquared, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  rfl

theorem normSquared_pos {A : Type*} [Fintype A] (x : A → ℂ) (hn : x ≠ 0) :
    0 < normSquared x := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  exact (Complex.normSq_pos.mpr ha).trans_le
    (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (x i)) (Finset.mem_univ a))

private theorem dot_tmul (x x' : M → ℂ) (y y' : N → ℂ) :
    hdot (binary M N (x ⊗ₜ[ℂ] y)) (binary M N (x' ⊗ₜ[ℂ] y')) =
      hdot x x' * hdot y y' := by
  simp only [hdot,binary_tmul,star_mul,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ac_rfl

private theorem axis_orthogonal {a b : Z} (h : a ≠ b) (c d : ℂ) :
    hdot (fun x => c * MonomialAxis.axis a x) (fun x => d * MonomialAxis.axis b x) = 0 := by
  classical
  unfold hdot
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : a = x
  · subst x; simp [MonomialAxis.axis,Ne.symm h]
  · simp [MonomialAxis.axis,hx]

/-- If a unitary takes a product basis to weighted coordinate axes,
the two local bases are already orthogonal, without using a spectral
theorem for non-normal operators. -/
theorem orthogonal_of_product_axes (L : ((M × N) → ℂ) ≃ₗ[ℂ] (Z → ℂ))
    (hL : IsUnitary L) (a : Basis I ℂ (M → ℂ)) (b : Basis J ℂ (N → ℂ))
    (i₀ : I) (j₀ : J) (e : I × J ≃ Z) (κ : I × J → ℂ)
    (h : ∀ k z, L (binary _ _ (a k.1 ⊗ₜ[ℂ] b k.2)) z =
      κ k * MonomialAxis.axis (e k) z) :
    (∀ i i', i ≠ i' → hdot (a i) (a i') = 0) ∧
      (∀ j j', j ≠ j' → hdot (b j) (b j') = 0) := by
  classical
  have ho (p q : I × J) (hne : p ≠ q) :
      hdot (a p.1) (a q.1) * hdot (b p.2) (b q.2) = 0 := by
    rw [← dot_tmul,← hL]
    rw [funext (h p), funext (h q)]
    exact axis_orthogonal (fun hpq => hne (e.injective hpq)) _ _
  have h₁ : hdot (a i₀) (a i₀) ≠ 0 := by
    rw [hdot_self]
    exact Complex.ofReal_ne_zero.mpr (normSquared_pos _ (Basis.ne_zero a i₀)).ne'
  have h₂ : hdot (b j₀) (b j₀) ≠ 0 := by
    rw [hdot_self]
    exact Complex.ofReal_ne_zero.mpr (normSquared_pos _ (Basis.ne_zero b j₀)).ne'
  refine ⟨fun i i' hi => ?_,fun j j' hj => ?_⟩
  · exact (mul_eq_zero.mp (ho (i,j₀) (i',j₀) (fun h => hi (congrArg Prod.fst h)))).resolve_right h₂
  · exact (mul_eq_zero.mp (ho (i₀,j) (i₀,j') (fun h => hj (congrArg Prod.snd h)))).resolve_left h₁

theorem hdot_smul {A : Type*} [Fintype A] (c d : ℂ) (x y : A → ℂ) :
    hdot (c • x) (d • y) = star c * d * hdot x y := by
  simp only [hdot,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

noncomputable def normalizedBasis (a : Basis I ℂ (M → ℂ)) : Basis I ℂ (M → ℂ) :=
  a.unitsSMul (fun i => Units.mk0 ((Real.sqrt (normSquared (a i)) : ℂ)⁻¹) (inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos
      (normSquared_pos _ (Basis.ne_zero a i))).ne')))

theorem normalizedBasis_apply (a : Basis I ℂ (M → ℂ)) (i : I) :
    normalizedBasis a i = ((Real.sqrt (normSquared (a i)) : ℂ)⁻¹) • a i := by
  rw [normalizedBasis, Basis.unitsSMul_apply]
  rfl

theorem normalizedBasis_orthonormal (a : Basis I ℂ (M → ℂ))
    (h : ∀ i j, i ≠ j → hdot (a i) (a j) = 0) (i j : I) :
    hdot (normalizedBasis a i) (normalizedBasis a j) = (open Classical in if i = j then 1 else 0) := by
  classical
  rw [normalizedBasis_apply,normalizedBasis_apply,hdot_smul]
  by_cases he : i = j
  · subst j
    have hp : 0 < normSquared (a i) := normSquared_pos _ (Basis.ne_zero a i)
    have hn : ((Real.sqrt (normSquared (a i))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hp).ne'
    rw [if_pos rfl,hdot_self]
    have hr : ((Real.sqrt (normSquared (a i)) : ℂ) *
        (Real.sqrt (normSquared (a i)) : ℂ)) = (normSquared (a i) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp.le]
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← hr]
    field_simp
  · simp [he,h _ _ he]

/-- A weighted permutation is unitary precisely when every local weight
has unit modulus. -/
theorem unitary_monomial_iff [DecidableEq M] [DecidableEq N]
    (L : (M → ℂ) ≃ₗ[ℂ] (N → ℂ)) (e : M ≃ N) (κ : M → ℂ)
    (h : ∀ g z, L g z = κ (e.symm z) * g (e.symm z)) :
    IsUnitary L ↔ ∀ x, star (κ x) * κ x = 1 := by
  classical
  have hh (g f : M → ℂ) :
      hdot (L g) (L f) = ∑ x, (star (κ x) * κ x) * (star (g x) * f x) := by
    unfold hdot
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro i _
    simp only [h,Equiv.symm_apply_apply,star_mul]
    ac_rfl
  constructor
  · intro he i
    have hi := he (Pi.single i 1) (Pi.single i 1)
    rw [hh] at hi
    unfold hdot at hi
    simp [Pi.single_apply, mul_ite] at hi
    exact hi
  · intro he g f
    rw [hh]
    simp only [he,one_mul,hdot]

section ProductNorm

open GraphCoefficients GraphRigidity CoordinateAction

private theorem hdot_mulVec (F : Matrix N M ℂ) (x y : M → ℂ) :
    hdot (F.mulVec x) (F.mulVec y) = hdot x ((Fᴴ * F).mulVec y) := by
  change star (F.mulVec x) ⬝ᵥ F.mulVec y = star x ⬝ᵥ (Fᴴ * F).mulVec y
  calc
    _ = (star x ᵥ* Fᴴ) ⬝ᵥ F.mulVec y := by rw [Matrix.vecMul_conjTranspose,star_star]
    _ = _ := by rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]

theorem matrix_unitary [DecidableEq M] (L : (M → ℂ) ≃ₗ[ℂ] (N → ℂ))
    (h : IsUnitary L) :
    L.toLinearMap.toMatrix'ᴴ * L.toLinearMap.toMatrix' = 1 := by
  classical
  let F := L.toLinearMap.toMatrix'
  apply Matrix.mulVec_injective
  funext y a
  have he := h (Pi.single a 1) y
  change hdot (L.toLinearMap (Pi.single a 1)) (L.toLinearMap y) = _ at he
  rw [← LinearMap.toMatrix'_mulVec,← LinearMap.toMatrix'_mulVec,hdot_mulVec] at he
  change hdot (Pi.single a 1) ((Fᴴ*F).mulVec y) = hdot (Pi.single a 1) y at he
  simp [hdot,Pi.single_apply,ite_mul] at he
  simp [F,he]

theorem unitary_of_matrix [DecidableEq M] (L : (M → ℂ) ≃ₗ[ℂ] (N → ℂ))
    (h : L.toLinearMap.toMatrix'ᴴ * L.toLinearMap.toMatrix' = 1) : IsUnitary L := by
  intro x y
  change hdot (L.toLinearMap x) (L.toLinearMap y) = _
  rw [← LinearMap.toMatrix'_mulVec,← LinearMap.toMatrix'_mulVec,hdot_mulVec,h,Matrix.one_mulVec]

variable {V : Type*} [Fintype V] [DecidableEq V] {A B : V → Type*}
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (A i)]

theorem hdot_productAction (L : SiteChange A B) (h : ∀ i, IsUnitary (L i))
    (u v : Words A → ℂ) : hdot (productAction L u) (productAction L v) = hdot u v := by
  classical
  let F (i : V) := (L i).toLinearMap.toMatrix'
  have hF : (kernel F)ᴴ = kernel (fun i => (F i)ᴴ) := by
    ext x y
    change star (∏ i, F i (y i) (x i)) = ∏ i, star (F i (y i) (x i))
    exact map_prod (starRingEnd ℂ) _ _
  change hdot ((kernel F).mulVec u) ((kernel F).mulVec v) = _
  rw [hdot_mulVec,hF,kernel_comp]
  have he (i : V) : (F i)ᴴ * F i = 1 := matrix_unitary (L i) (h i)
  simp only [he,kernel_id,Matrix.one_mulVec]

omit [∀ i, DecidableEq (A i)] in
/-- The positive common scaling used for the normalized graph
coefficients gives unit squared norm. -/
theorem normalized_graph_unit {G : SimpleGraph V} [∀ i, AddCommGroup (A i)]
    (S : GraphIsometry.System G A) : hdot (normalized S) (normalized S) = 1 := by
  classical
  change hdot (normalization A • S.amplitude) (normalization A • S.amplitude) = 1
  rw [hdot_smul]
  have hu (w : Words A) : star (S.amplitude w) * S.amplitude w = 1 := by
    rw [mul_comm]
    exact GraphCoefficients.graphPhase_unit G A S.phases S.phases_symm w
  simp only [hdot,hu,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  unfold normalization
  have he : star (∏ i, ((Real.sqrt (Fintype.card (A i) : ℝ) : ℝ) : ℂ)⁻¹) =
      ∏ i, star (((Real.sqrt (Fintype.card (A i) : ℝ) : ℝ) : ℂ)⁻¹) :=
    map_prod (starRingEnd ℂ) _ _
  rw [he,← Finset.prod_mul_distrib,Fintype.card_pi,Nat.cast_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  have hpos : 0 < (Fintype.card (A i) : ℝ) := by exact_mod_cast Fintype.card_pos
  let c : ℂ := ((Real.sqrt (Fintype.card (A i) : ℝ) : ℝ) : ℂ)
  have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hpos).ne'
  have hc : c * c = (Fintype.card (A i) : ℂ) := by
    unfold c
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hpos.le,Complex.ofReal_natCast]
  change star c⁻¹ * c⁻¹ * (Fintype.card (A i) : ℂ) = 1
  have hr : star c = c := by simp [c]
  rw [star_inv₀,hr,← hc]
  field_simp

end ProductNorm

end CatalyticCodes.UnitaryAxes

#print axioms CatalyticCodes.UnitaryAxes.orthogonal_of_product_axes

#print axioms CatalyticCodes.UnitaryAxes.normalizedBasis_orthonormal

#print axioms CatalyticCodes.UnitaryAxes.unitary_monomial_iff

#print axioms CatalyticCodes.UnitaryAxes.hdot_productAction

#print axioms CatalyticCodes.UnitaryAxes.normalized_graph_unit

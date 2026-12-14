import CatalyticCodes.UnitaryAxes
import CatalyticCodes.WeightedRelabelling

/-! # Unitary factor changes and normalized weighted relabellings -/

open scoped BigOperators Matrix TensorProduct
namespace CatalyticCodes.UnitaryChanges

open Module FactorCut GraphCoefficients GraphRigidity CoordinateAction GroupedAction
open WeightedRelabelling UnitaryAxes

theorem unitary_symm {M N : Type*} [Fintype M] [Fintype N]
    (L : (M → ℂ) ≃ₗ[ℂ] (N → ℂ)) (h : IsUnitary L) : IsUnitary L.symm := by
  intro x y
  simpa using (h (L.symm x) (L.symm y)).symm

theorem unitary_trans {M N P : Type*} [Fintype M] [Fintype N] [Fintype P]
    (L : (M → ℂ) ≃ₗ[ℂ] (N → ℂ)) (F : (N → ℂ) ≃ₗ[ℂ] (P → ℂ))
    (hL : IsUnitary L) (hF : IsUnitary F) : IsUnitary (L.trans F) := by
  intro x y
  exact (hF (L x) (L y)).trans (hL x y)

theorem basis_symm_single {I E : Type*} [Finite I] [DecidableEq I]
    [AddCommGroup E] [Module ℂ E] (a : Basis I ℂ E) (i : I) :
    a.equivFun.symm (Pi.single i 1) = a i := by
  apply a.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  simp [Basis.equivFun_self,Pi.single_apply,eq_comm]

theorem orthonormal_coordinate_change {M I : Type*} [Fintype M] [Fintype I] [DecidableEq I]
    (a : Basis I ℂ (M → ℂ))
    (h : ∀ i j, hdot (a i) (a j) = if i = j then 1 else 0) :
    IsUnitary a.equivFun := by
  classical
  apply unitary_symm a.equivFun.symm
  apply unitary_of_matrix
  let F := a.equivFun.symm.toLinearMap.toMatrix'
  change Fᴴ*F = 1
  have e i j : F i j = a j i := by
    unfold F
    rw [LinearMap.toMatrix'_apply]
    change a.equivFun.symm (Pi.single j 1) i = _
    rw [basis_symm_single]
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,e,Matrix.one_apply]
  exact h i j

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {X Y P Q : V → Type*}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

omit [Fintype V] [DecidableEq V] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)] in
theorem grouped_unitary (L : SiteChange X P) (H : SiteChange Y Q)
    (l : ∀ i, IsUnitary (L i)) (h : ∀ i, IsUnitary (H i)) (i : V) :
    IsUnitary (groupedChange L H i) := by
  classical
  apply unitary_of_matrix
  let M := (L i).toLinearMap.toMatrix'
  let N := (H i).toLinearMap.toMatrix'
  have hm : (groupedChange L H i).toLinearMap.toMatrix' = combine M N := by
    ext x y
    exact groupedMatrix L H i x y
  have hc : (combine M N)ᴴ = combine Mᴴ Nᴴ := by
    ext a b
    simp
  rw [hm,hc,combine_mul,matrix_unitary (L i) (l i), matrix_unitary (H i) (h i),combine_one]

section Rescale

variable [Nonempty V]

noncomputable def weightedChange (e : ∀ i, X i ≃ P i)
    (w : ∀ i, X i → ℂ) (nw : ∀ i x, w i x ≠ 0) : SiteChange P X :=
  fun i => (LinearEquiv.funCongrLeft ℂ ℂ (e i)).trans (diagonalEquiv (w i) (nw i))

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Nonempty V] in
theorem weightedChange_eq (e : ∀ i, X i ≃ P i)
    (w : ∀ i, X i → ℂ) (nw : ∀ i x, w i x ≠ 0) (T : Words P → ℂ) (x : Words X) :
    productAction (weightedChange e w nw) T x = (∏ i, w i (x i)) * T (fun i => e i (x i)) := by
  have h (i : V) (g : P i → ℂ) (b : X i) :
      weightedChange e w nw i g b = w i ((e i).symm ((e i).symm.symm b)) * g ((e i).symm.symm b) := by
    change w i b * g (e i b) = _
    simp
  have hx : (fun i => (e i).symm (e i (x i))) = x := by funext i; simp
  conv_lhs => rw [← hx,monomial_action (weightedChange e w nw) (fun i => (e i).symm)
    (fun i a => w i ((e i).symm a)) h]
  simp

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem weightedChange_unitary (e : ∀ i, X i ≃ P i) (w : ∀ i, X i → ℂ)
    (nw : ∀ i x, w i x ≠ 0) (hw : ∀ i x, star (w i x) * w i x = 1) (i : V) :
    IsUnitary (weightedChange e w nw i) := by
  apply (unitary_monomial_iff (weightedChange e w nw i) (e i).symm
    (fun a => w i ((e i).symm a)) _).mpr (fun a => hw i _)
  intro g b
  change w i b * g (e i b) = _
  simp

/-- If both states are normalized, a factored unit-modulus weight and
an unspecified scalar identify them by a local unitary. The equality
of norms forces the scalar to have unit modulus as well. -/
theorem exact_unitary_rescaling (e : ∀ i, X i ≃ P i)
    (U : Words X → ℂ) (T : Words P → ℂ)
    (hU : hdot U U = 1) (hT : hdot T T = 1)
    (c : ℂ) (w : ∀ i, X i → ℂ) (hw : ∀ i x, star (w i x) * w i x = 1)
    (h : ∀ x, U x = c * (∏ i, w i (x i)) * T (fun i => e i (x i))) :
    ∃ L : SiteChange P X, (∀ i, IsUnitary (L i)) ∧ U = productAction L T := by
  classical
  let k : V := Classical.choice inferInstance
  have nw i x : w i x ≠ 0 := fun hz => by simpa [hz] using hw i x
  let L₀ := weightedChange e w nw
  have h₀ (x : Words X) : productAction L₀ T x = (∏ i, w i (x i)) * T (fun i => e i (x i)) :=
    weightedChange_eq e w nw T x
  have hsum : U = c • productAction L₀ T := by
    funext x
    have he := h x
    rw [mul_assoc,← h₀] at he
    exact he
  have hc : star c * c = 1 := by
    rw [hsum,hdot_smul,hdot_productAction L₀ (weightedChange_unitary e w nw hw),hT,mul_one] at hU
    exact hU
  let w' (i : V) (x : X i) := if i = k then c * w i x else w i x
  have hw' i x : star (w' i x) * w' i x = 1 := by
    by_cases hi : i = k
    · simp only [w',hi,if_true,star_mul]
      calc
        _ = (star c*c) * (star (w i x) * w i x) := by ac_rfl
        _ = _ := by rw [hc,hw,one_mul]
    · simp only [w',if_neg hi]
      exact hw i x
  have nw' i x : w' i x ≠ 0 := fun hz => by simpa [hz] using hw' i x
  refine ⟨weightedChange e w' nw',weightedChange_unitary e w' nw' hw',funext (fun x => ?_)⟩
  rw [weightedChange_eq,h]
  have hp : (∏ i, w' i (x i)) = c * ∏ i, w i (x i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun i => w i (x i)) (Finset.mem_univ k)]
    simp only [w',if_true]
    rw [mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.ne_of_mem_erase hi]
  rw [hp]

end Rescale
end CatalyticCodes.UnitaryChanges

#print axioms CatalyticCodes.UnitaryChanges.exact_unitary_rescaling

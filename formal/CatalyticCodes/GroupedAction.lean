import CatalyticCodes.CutBasis
import CatalyticCodes.GraphRigidity

/-! # Relabelling the two separate factors before grouping their sites -/

open scoped TensorProduct BigOperators
namespace CatalyticCodes.GroupedAction

open FactorCut GraphCoefficients GraphRigidity CoordinateAction

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {X Y P Q R : V → Type*}
variable [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (P j)] [∀ j, Fintype (Q j)]
variable [∀ j, DecidableEq (X j)] [∀ j, DecidableEq (Y j)]
variable [∀ j, DecidableEq (P j)] [∀ j, DecidableEq (Q j)]

noncomputable def groupedChange (L : SiteChange X P) (H : SiteChange Y Q) :
    SiteChange (fun i => X i × Y i) (fun i => P i × Q i) :=
  fun i => (binary (X i) (Y i)).symm.trans
    ((TensorProduct.congr (L i) (H i)).trans (binary (P i) (Q i)))

private lemma elementary {M N : Type*} [DecidableEq M] [DecidableEq N] (m : M) (n : N) :
    (fun z : M × N => (Pi.single m 1 : M → ℂ) z.1 * (Pi.single n 1 : N → ℂ) z.2) =
      Pi.single (m,n) 1 := by
  funext z
  rcases z with ⟨a,b⟩
  simp only [Pi.single_apply,Prod.mk.injEq]
  by_cases ha : a = m <;> by_cases hb : b = n <;> simp [ha,hb]

omit [Fintype V] [DecidableEq V] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
  [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)] in
theorem groupedChange_apply_binary (L : SiteChange X P) (H : SiteChange Y Q)
    (i : V) (x : X i → ℂ) (y : Y i → ℂ) :
    groupedChange L H i (binary _ _ (x ⊗ₜ[ℂ] y)) = binary _ _ (L i x ⊗ₜ[ℂ] H i y) := by
  simp [groupedChange,TensorProduct.congr_tmul]

omit [Fintype V] [DecidableEq V] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] in
theorem groupedChange_symm_single (L : SiteChange X P) (H : SiteChange Y Q)
    (i : V) (p : P i) (q : Q i) :
    (groupedChange L H i).symm (Pi.single (p,q) 1) =
      binary _ _ ((L i).symm (Pi.single p 1) ⊗ₜ[ℂ] (H i).symm (Pi.single q 1)) := by
  apply (groupedChange L H i).injective
  rw [LinearEquiv.apply_symm_apply, groupedChange_apply_binary]
  simp only [LinearEquiv.apply_symm_apply]
  funext z
  rw [binary_tmul]
  exact congrFun (elementary p q).symm z

omit [Fintype V] [DecidableEq V] [∀ j, DecidableEq (P j)] [∀ j, DecidableEq (Q j)] in
theorem groupedMatrix (L : SiteChange X P) (H : SiteChange Y Q)
    (i : V) (b : P i × Q i) (a : X i × Y i) :
    (groupedChange L H i).toLinearMap.toMatrix' b a =
      (L i).toLinearMap.toMatrix' b.1 a.1 * (H i).toLinearMap.toMatrix' b.2 a.2 := by
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  have eq : (binary (X i) (Y i)).symm (Pi.single a 1) =
      (Pi.single a.1 1 : X i → ℂ) ⊗ₜ[ℂ] (Pi.single a.2 1 : Y i → ℂ) := by
    apply (binary (X i) (Y i)).injective
    rw [LinearEquiv.apply_symm_apply]
    funext z
    rw [binary_tmul]
    exact congrFun (elementary a.1 a.2).symm z
  change binary (P i) (Q i) (TensorProduct.congr (L i) (H i)
    ((binary (X i) (Y i)).symm (Pi.single a 1))) b = _
  rw [eq,TensorProduct.congr_tmul,binary_tmul]
  rfl

private def wordsProd : Words (fun i => X i × Y i) ≃ Words X × Words Y where
  toFun w := (fun i => (w i).1,fun i => (w i).2)
  invFun w := fun i => (w.1 i,w.2 i)
  left_inv w := by funext i; rfl
  right_inv w := by cases w; rfl

omit [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)] in
/-- A grouped change obtained from separate changes acts separately on
the two layers of a pure grouped product. -/
theorem productAction_grouped (L : SiteChange X P) (H : SiteChange Y Q)
    (U : Words X → ℂ) (W : Words Y → ℂ) :
    productAction (groupedChange L H) (group U W) =
      group (productAction L U) (productAction H W) := by
  classical
  funext w
  unfold productAction
  change (∑ x : Words (fun i => X i × Y i),
    kernel (fun i => (groupedChange L H i).toLinearMap.toMatrix') w x * group U W x) = _
  rw [← Equiv.sum_comp (wordsProd (X := X) (Y := Y)).symm,Fintype.sum_prod_type]
  simp only [kernel_apply,groupedMatrix,Finset.prod_mul_distrib]
  change (∑ x : Words X, ∑ y : Words Y,
    ((∏ i, (L i).toLinearMap.toMatrix' (w i).1 (x i)) *
       (∏ i, (H i).toLinearMap.toMatrix' (w i).2 (y i))) * (U x * W y)) =
    (∑ x : Words X, (∏ i, (L i).toLinearMap.toMatrix' (w i).1 (x i)) * U x) *
      (∑ y : Words Y, (∏ i, (H i).toLinearMap.toMatrix' (w i).2 (y i)) * W y)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

variable [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem productAction_comp (L : SiteChange X P) (H : SiteChange P R) (U : Words X → ℂ) :
    productAction (fun i => (L i).trans (H i)) U = productAction H (productAction L U) := by
  classical
  have h (i : V) : ((L i).trans (H i)).toLinearMap.toMatrix' =
      (H i).toLinearMap.toMatrix' * (L i).toLinearMap.toMatrix' := by
    change ((H i).toLinearMap.comp (L i).toLinearMap).toMatrix' = _
    rw [LinearMap.toMatrix'_comp]
  simp only [productAction,Matrix.mulVec_mulVec,kernel_comp,h]

theorem productAction_id (U : Words X → ℂ) :
    productAction (fun i => LinearEquiv.refl ℂ (X i → ℂ)) U = U := by
  classical
  unfold productAction
  have h (i : V) : (LinearEquiv.refl ℂ (X i → ℂ)).toLinearMap.toMatrix' = 1 := by simp
  simp only [h,kernel_id,Matrix.one_mulVec]

theorem productAction_inverse (L : SiteChange X P) (U : Words X → ℂ) :
    productAction (fun i => (L i).symm) (productAction L U) = U := by
  rw [← productAction_comp L (fun i => (L i).symm)]
  simp only [LinearEquiv.self_trans_symm,productAction_id]

/-- Matrix columns in the coordinate axes give the usual formula
for a weighted permutation on arbitrary vectors. -/
theorem monomial_formula {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (L : (A → ℂ) ≃ₗ[ℂ] (B → ℂ)) (f : A ≃ B) (κ : A → ℂ)
    (h : ∀ a b, L (Pi.single a 1) b = κ a * MonomialAxis.axis (f a) b) :
    ∀ g b, L g b = κ (f.symm b) * g (f.symm b) := by
  classical
  intro g b
  change L.toLinearMap g b = _
  rw [← LinearMap.toMatrix'_mulVec L.toLinearMap g]
  change (∑ a : A, L.toLinearMap.toMatrix' b a * g a) = _
  simp only [LinearMap.toMatrix'_apply,LinearEquiv.coe_coe,h]
  rw [Finset.sum_eq_single (f.symm b)]
  · simp [MonomialAxis.axis]
  · intro a _ ha
    have he : f a ≠ b := fun hz => ha (f.eq_symm_apply.mpr hz)
    simp [MonomialAxis.axis,he]
  · simp

end CatalyticCodes.GroupedAction

#print axioms CatalyticCodes.GroupedAction.productAction_grouped

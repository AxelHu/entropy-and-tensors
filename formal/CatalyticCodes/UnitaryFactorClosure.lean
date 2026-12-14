import CatalyticCodes.UnitaryRecovery

/-! # Unitary factor closure of normalized pairing graph states -/

open scoped BigOperators TensorProduct
namespace CatalyticCodes.UnitaryFactorClosure

open Module ClosedStar GraphCoefficients GraphIsometry GraphRigidity
open GraphFactorClosure FactorCut FactorLink CoordinateAction GroupedAction
open UnitaryAxes UnitaryChanges UnitaryRecovery

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] [∀ i, Fintype (G.neighborSet i)]
variable {A : V → Type*} [∀ i, Fintype (A i)] [∀ i, AddCommGroup (A i)] [∀ i, DecidableEq (A i)]
variable {X Y : V → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]

private theorem nonempty_basis_index {M I : Type*} [Nonempty M]
    (a : Basis I ℂ (M → ℂ)) : Nonempty I := by
  by_contra! h
  letI : IsEmpty I := h
  have he : a.repr (fun _ => 1) = 0 := Subsingleton.elim _ _
  have hn : (fun _ : M => (1 : ℂ)) = 0 := a.repr.injective (he.trans (map_zero a.repr).symm)
  exact one_ne_zero (congrFun hn (Classical.choice inferInstance))

omit [Nonempty V] in
private theorem nonempty_alphabet {P : V → Type*} [∀ i, Fintype (P i)]
    (a : Words P → ℂ) (h : hdot a a = 1) (i : V) : Nonempty (P i) := by
  by_contra! he
  letI : IsEmpty (P i) := he
  have ha : a = 0 := funext (fun w => isEmptyElim (w i))
  simp [ha,hdot] at h

set_option maxHeartbeats 850000 in
private noncomputable def unitary_from_bases (S : System G A) (girth : 5 ≤ G.egirth)
    (neighbor : ∀ i, ∃ j, G.Adj i j) (U : Words X → ℂ) (W : Words Y → ℂ)
    (hnU : hdot U U = 1) (hnW : hdot W W = 1)
    (L : SiteChange (GraphFactorClosure.Both (X := X) (Y := Y)) A)
    (hL : normalized S = productAction L (group U W)) (huL : ∀ i, IsUnitary (L i))
    (I : V → Type*) (J : V → Type*) [∀ i, Nonempty (I i)] [∀ i, Nonempty (J i)]
    (a : ∀ i, Basis (I i) ℂ (X i → ℂ)) (b : ∀ i, Basis (J i) ℂ (Y i → ℂ))
    (f : ∀ i, I i × J i ≃ A i) (κ : ∀ i, I i × J i → ℂ)
    (hf : ∀ i k z, L i (binary _ _ (a i k.1 ⊗ₜ[ℂ] b i k.2)) z =
      κ i k * MonomialAxis.axis (f i k) z) : UnitaryConclusion S U W := by
  classical
  letI (i : V) : Finite (I i) := Module.Finite.finite_basis (a i)
  letI (i : V) : Finite (J i) := Module.Finite.finite_basis (b i)
  letI (i : V) : Fintype (I i) := Fintype.ofFinite (I i)
  letI (i : V) : Fintype (J i) := Fintype.ofFinite (J i)
  let an (i : V) := normalizedBasis (a i)
  let bn (i : V) := normalizedBasis (b i)
  have orth (i : V) := orthogonal_of_product_axes (L i) (huL i) (a i) (b i)
    (Classical.choice inferInstance) (Classical.choice inferInstance) (f i) (κ i) (hf i)
  let C : SiteChange X I := fun i => (an i).equivFun
  let D : SiteChange Y J := fun i => (bn i).equivFun
  have hC (i : V) : IsUnitary (C i) :=
    orthonormal_coordinate_change (an i) (normalizedBasis_orthonormal (a i) (orth i).1)
  have hD (i : V) : IsUnitary (D i) :=
    orthonormal_coordinate_change (bn i) (normalizedBasis_orthonormal (b i) (orth i).2)
  let C' := groupedChange C D
  let L' : SiteChange (fun i => I i × J i) A := fun i => (C' i).symm.trans (L i)
  have huL' i : IsUnitary (L' i) :=
    unitary_trans _ _ (unitary_symm _ (grouped_unitary C D hC hD i)) (huL i)
  let U' := productAction C U
  let W' := productAction D W
  have heU : hdot U' U' = 1 := (hdot_productAction C hC U U).trans hnU
  have heW : hdot W' W' = 1 := (hdot_productAction D hD W W).trans hnW
  have changed : normalized S = productAction L' (group U' W') := by
    rw [← productAction_grouped C D U W,← productAction_comp]
    have he : (fun i => (C' i).trans (L' i)) = L := by
      funext i
      ext x z
      simp [L']
    exact hL.trans (congrArg (fun M => productAction M (group U W)) he).symm
  let ca (i : V) (x : I i) : ℂ := ((Real.sqrt (normSquared (a i x)) : ℂ)⁻¹)
  let cb (i : V) (y : J i) : ℂ := ((Real.sqrt (normSquared (b i y)) : ℂ)⁻¹)
  let ν (i : V) (k : I i × J i) := (ca i k.1 * cb i k.2) * κ i k
  have haxis (i : V) (k : I i × J i) (z : A i) :
      L' i (Pi.single k 1) z = ν i k * MonomialAxis.axis (f i k) z := by
    change L i ((groupedChange C D i).symm (Pi.single (k.1,k.2) 1)) z = _
    rw [groupedChange_symm_single]
    change L i (binary _ _ ((an i).equivFun.symm (Pi.single k.1 1) ⊗ₜ[ℂ]
      (bn i).equivFun.symm (Pi.single k.2 1))) z = _
    rw [basis_symm_single,basis_symm_single]
    unfold an bn
    rw [normalizedBasis_apply,normalizedBasis_apply]
    change L i (binary _ _ ((ca i k.1 • a i k.1) ⊗ₜ[ℂ]
      (cb i k.2 • b i k.2))) z = _
    rw [TensorProduct.tmul_smul,← TensorProduct.smul_tmul',smul_smul,map_smul,map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,hf,ν]
    ac_rfl
  have hm i := monomial_formula (L' i) (f i) (ν i) (haxis i)
  have kn (i : V) := (unitary_monomial_iff (L' i) (f i) (ν i) (hm i)).mp (huL' i)
  have heq (w : Words (fun i => I i × J i)) : normalized S (fun i => f i (w i)) =
      (∏ i, ν i (w i)) * (U' (fun i => (w i).1) * W' (fun i => (w i).2)) := by
    rw [changed,monomial_action L' f ν hm]
    rfl
  let R := recover_unitary S girth neighbor (fun i => Classical.choice inferInstance)
    (fun i => Classical.choice inferInstance) f ν kn U' W' heU heW heq
  let r := R.factors
  refine ⟨⟨r.P,r.Q,r.cover,r.disjoint,r.cross,r.firstG,r.secondG,r.firstG_restricts,r.secondG_restricts,
    (fun i => (r.firstChange i).trans (C i).symm),(fun i => (r.secondChange i).trans (D i).symm),?_,?_⟩,
    (fun i => unitary_trans _ _ (R.left_unitary i) (unitary_symm _ (hC i))),
    (fun i => unitary_trans _ _ (R.right_unitary i) (unitary_symm _ (hD i)))⟩
  · rw [productAction_comp,← r.first_eq]
    exact (productAction_inverse C U).symm
  · rw [productAction_comp,← r.second_eq]
    exact (productAction_inverse D W).symm

set_option maxHeartbeats 550000 in
/-- From unitary equivalence of the normalized graph state and two
normalized pure factors, recover exact unitary equivalences of both
factors to the graph states of the orthogonal summands. -/
noncomputable def unitary_factor_closure (S : System G A) (girth : 5 ≤ G.egirth)
    (degree : ∀ i, 2 ≤ G.degree i) (U : Words X → ℂ) (W : Words Y → ℂ)
    (hnU : hdot U U = 1) (hnW : hdot W W = 1)
    (L : SiteChange (GraphFactorClosure.Both (X := X) (Y := Y)) A)
    (hL : normalized S = productAction L (group U W)) (huL : ∀ i, IsUnitary (L i)) :
    UnitaryConclusion S U W := by
  classical
  letI (i : V) : Nonempty (X i) := nonempty_alphabet U hnU i
  letI (i : V) : Nonempty (Y i) := nonempty_alphabet W hnW i
  let c := normalization A
  let U₀ : Words X → ℂ := c⁻¹ • U
  have hc : c ≠ 0 := normalization_ne_zero A
  have hs : group U₀ W = c⁻¹ • group U W := by
    funext w
    simp [U₀,group,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have raw : S.amplitude = productAction L (group U₀ W) := by
    rw [hs,productAction_smul,← hL]
    funext w
    change S.amplitude w = c⁻¹ * (c * S.amplitude w)
    simp [hc]
  let F (k : V) := (L k).toLinearMap.toMatrix'
  let H (k : V) := (L k).symm.toLinearMap.toMatrix'
  have hF (i : V) : H i * F i = 1 := by
    unfold F H
    rw [← LinearMap.toMatrix'_comp]
    simp
  have hH (i : V) : F i * H i = 1 := by
    unfold F H
    rw [← LinearMap.toMatrix'_comp]
    simp
  have inv : group U₀ W = (kernel H).mulVec S.amplitude := by
    change group U₀ W = productAction (fun i => (L i).symm) S.amplitude
    rw [raw,productAction_inverse]
  have neighbor i := (G.degree_pos_iff_exists_adj i).mp (by have := degree i; omega)
  have each (j : V) :
      ∃ (I : Set (X j → ℂ)) (J : Set (Y j → ℂ))
        (a : Basis I ℂ (X j → ℂ)) (b : Basis J ℂ (Y j → ℂ))
        (f : I × J ≃ A j) (κ : I × J → ℂ), (∀ z, κ z ≠ 0) ∧
          ∀ k z, L j (binary _ _ (a k.1 ⊗ₜ[ℂ] b k.2)) z =
            κ k * MonomialAxis.axis (f k) z := by
    obtain ⟨i,h⟩ := neighbor j
    let jj : G.neighborSet i := ⟨j,G.symm h⟩
    have gb := faithful_change G i jj H F hH hF S.amplitude (group U₀ W) inv
      (faithful_graph G i jj S girth degree)
    obtain ⟨fu,fw⟩ := faithful_split G i jj U₀ W gb
    exact local_factor_axes S girth degree U₀ W L raw i jj (grouped_mem_iff G i jj U₀ W fu fw)
  choose I J a b f κ hκ haxis using each
  letI (i : V) : Nonempty (I i) := nonempty_basis_index (a i)
  letI (i : V) : Nonempty (J i) := nonempty_basis_index (b i)
  exact unitary_from_bases S girth neighbor U W hnU hnW L hL huL
    (fun i => ↥(I i)) (fun i => ↥(J i)) a b f κ haxis

open Classical in
structure TensorUnitaryConclusion (S : System G A)
    (U : ⨂[ℂ] i, X i → ℂ) (W : ⨂[ℂ] i, Y i → ℂ) where
  factors : TensorFactorConclusion S U W
  first_unitary : ∀ i, IsUnitary (factors.algebra.firstChange i)
  second_unitary : ∀ i, IsUnitary (factors.algebra.secondChange i)

/-- The unitary refinement on the actual normalized tensor products
of the original factors. -/
noncomputable def tensor_unitary_factor_closure (S : System G A) (girth : 5 ≤ G.egirth)
    (degree : ∀ i, 2 ≤ G.degree i) (U : ⨂[ℂ] i, X i → ℂ) (W : ⨂[ℂ] i, Y i → ℂ)
    (hnU : hdot (GraphTensor.coordinates X U) (GraphTensor.coordinates X U) = 1)
    (hnW : hdot (GraphTensor.coordinates Y W) (GraphTensor.coordinates Y W) = 1)
    (L : SiteChange (GraphFactorClosure.Both (X := X) (Y := Y)) A)
    (hL : PiTensorProduct.congr L (groupedState U W) = GraphTensor.state S)
    (huL : ∀ i, IsUnitary (L i)) :
    TensorUnitaryConclusion S U W := by
  classical
  let u := GraphTensor.coordinates X U
  let w := GraphTensor.coordinates Y W
  have eq : normalized S = productAction L (group u w) := by
    have h := congrArg (GraphTensor.coordinates A) hL
    rw [GraphTensor.action_coordinates] at h
    simpa [groupedState,GraphTensor.state,u,w] using h.symm
  let r := unitary_factor_closure S girth degree u w hnU hnW L eq huL
  refine ⟨⟨r.factors,(GraphTensor.coordinates X).injective ?_,
    (GraphTensor.coordinates Y).injective ?_⟩,r.left_unitary,r.right_unitary⟩
  · rw [GraphTensor.action_coordinates]
    simpa [GraphTensor.state,u] using r.factors.first_eq.symm
  · rw [GraphTensor.action_coordinates]
    simpa [GraphTensor.state,w] using r.factors.second_eq.symm

end CatalyticCodes.UnitaryFactorClosure

#print axioms CatalyticCodes.UnitaryFactorClosure.tensor_unitary_factor_closure

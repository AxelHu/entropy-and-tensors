import CatalyticCodes.FactorLink
import CatalyticCodes.FactorCut
import CatalyticCodes.GraphFactorRecovery
import CatalyticCodes.WeightedRelabelling
import CatalyticCodes.GraphTensor

/-! # Factor closure of pairing graph tensors -/

open scoped BigOperators TensorProduct
namespace CatalyticCodes.GraphFactorClosure
open ClosedStar GraphCoefficients GraphIsometry GraphRigidity GraphCovariance FactorCut FactorAxes
open CoordinateAction GroupedAction GraphFactorRecovery GraphSplitSystems GraphFactors FactorLink WeightedRelabelling Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] [∀ i, Fintype (G.neighborSet i)]
variable {A : V → Type*} [∀ i, Fintype (A i)] [∀ i, AddCommGroup (A i)] [∀ i, DecidableEq (A i)]
variable {X Y : V → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]

abbrev Both := fun i => X i × Y i

open Classical in
/-- A decomposition of all vertex groups, with orthogonal edge pairings,
and exact local equivalences between each factor and its graph state. -/
structure FactorConclusion (S : System G A) (U : Words X → ℂ) (W : Words Y → ℂ) where
  P : ∀ i, AddSubgroup (A i)
  Q : ∀ i, AddSubgroup (A i)
  cover : ∀ i x, ∃ u : P i, ∃ v : Q i, u.val+v.val=x
  disjoint : ∀ i a, a ∈ P i → a ∈ Q i → a = 0
  cross : ∀ i j (h : G.Adj i j), ∀ (u : P i) (v : Q j), S.edge i j h u.val v.val = 1
  firstG : System G (fun i => P i)
  secondG : System G (fun i => Q i)
  firstG_restricts : ∀ i j (h : G.Adj i j) a b,
    firstG.edge i j h a b = S.edge i j h a.val b.val
  secondG_restricts : ∀ i j (h : G.Adj i j) a b,
    secondG.edge i j h a b = S.edge i j h a.val b.val
  firstChange : SiteChange (fun i => P i) X
  secondChange : SiteChange (fun i => Q i) Y
  first_eq : U = productAction firstChange (normalized firstG)
  second_eq : W = productAction secondChange (normalized secondG)

variable [Nonempty V]

private theorem basis_symm_single {J E : Type*} [Finite J] [DecidableEq J]
    [AddCommGroup E] [Module ℂ E] (b : Basis J ℂ E) (x : J) :
    b.equivFun.symm (Pi.single x 1) = b x := by
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext y
  simp [Basis.equivFun_self,Pi.single_apply,eq_comm]

set_option maxHeartbeats 800000 in
/-- The part of factor closure after the intrinsic algebra has already
supplied local product eigenbases. This lemma only assumes an actual
local equivalence and these local product-axis descriptions. -/
noncomputable def recover_from_bases (S : System G A) (girth : 5 ≤ G.egirth)
    (neighbor : ∀ i, ∃ j, G.Adj i j)
    (U : Words X → ℂ) (W : Words Y → ℂ)
    (L : SiteChange (Both (X := X) (Y := Y)) A)
    (hL : S.amplitude = productAction L (group U W))
    (I : V → Type*) (J : V → Type*) [∀ i, Nonempty (I i)] [∀ i, Nonempty (J i)]
    (a : ∀ i, Basis (I i) ℂ (X i → ℂ)) (b : ∀ i, Basis (J i) ℂ (Y i → ℂ))
    (f : ∀ i, I i × J i ≃ A i) (κ : ∀ i, I i × J i → ℂ) (hk : ∀ i z, κ i z ≠ 0)
    (hf : ∀ i k z, L i (binary _ _ (a i k.1 ⊗ₜ[ℂ] b i k.2)) z =
      κ i k * MonomialAxis.axis (f i k) z) :
    FactorConclusion S U W := by
  classical
  letI (i : V) : Finite (I i) := Module.Finite.finite_basis (a i)
  letI (i : V) : Finite (J i) := Module.Finite.finite_basis (b i)
  letI (i : V) : Fintype (I i) := Fintype.ofFinite (I i)
  letI (i : V) : Fintype (J i) := Fintype.ofFinite (J i)
  let C : SiteChange X I := fun i => (a i).equivFun
  let D : SiteChange Y J := fun i => (b i).equivFun
  let C' := groupedChange C D
  let L' : SiteChange (fun i => I i × J i) A := fun i => (C' i).symm.trans (L i)
  let U' := productAction C U
  let W' := productAction D W
  have changed : S.amplitude = productAction L' (group U' W') := by
    rw [← productAction_grouped C D U W,← productAction_comp]
    have he : (fun i => (C' i).trans (L' i)) = L := by
      funext i
      ext x z
      simp [L']
    exact hL.trans (congrArg (fun M => productAction M (group U W)) he).symm
  have haxis (i : V) (k : I i × J i) (z : A i) :
      L' i (Pi.single k 1) z = κ i k * MonomialAxis.axis (f i k) z := by
    change L i ((groupedChange C D i).symm (Pi.single (k.1,k.2) 1)) z = _
    rw [groupedChange_symm_single]
    change L i (binary _ _ ((a i).equivFun.symm (Pi.single k.1 1) ⊗ₜ[ℂ]
        (b i).equivFun.symm (Pi.single k.2 1))) z = _
    rw [basis_symm_single,basis_symm_single]
    exact hf i k z
  have heq (w : Words (fun i => I i × J i)) : S.amplitude (fun i => f i (w i)) =
      (∏ i, κ i (w i)) * (U' (fun i => (w i).1) * W' (fun i => (w i).2)) := by
    rw [changed,monomial_action L' f κ (fun i => monomial_formula (L' i) (f i) (κ i) (haxis i))]
    rfl
  let R := recover_factors S f girth neighbor (fun i => Classical.choice inferInstance)
    (fun i => Classical.choice inferInstance) κ hk U' W' heq
  have leftEq (x : Words I) : U' x =
      (R.firstScalar / normalization (fun i => firstSub f i)) *
        (∏ i, R.firstWeight i (x i)) *
          normalized (firstSystem S f R.cross) (fun i => R.left i (x i)) := by
    rw [R.firstFormula]
    unfold normalized
    have hn := normalization_ne_zero (fun i => firstSub f i)
    field_simp
  have rightEq (y : Words J) : W' y =
      (R.secondScalar / normalization (fun i => secondSub f i)) *
        (∏ i, R.secondWeight i (y i)) *
          normalized (secondSystem S f R.cross) (fun i => R.right i (y i)) := by
    rw [R.secondFormula]
    unfold normalized
    have hn := normalization_ne_zero (fun i => secondSub f i)
    field_simp
  let hU := exact_rescaling R.left U' (normalized (firstSystem S f R.cross)) _
    (div_ne_zero R.scalar_ne.1 (normalization_ne_zero _)) _ R.weight_ne.1 leftEq
  let hW := exact_rescaling R.right W' (normalized (secondSystem S f R.cross)) _
    (div_ne_zero R.scalar_ne.2 (normalization_ne_zero _)) _ R.weight_ne.2 rightEq
  let T := Classical.choose hU
  let H := Classical.choose hW
  have hT := Classical.choose_spec hU
  have hH := Classical.choose_spec hW
  refine ⟨firstSub f,secondSub f,generated_cover f, generated_disjoint S f R.cross neighbor,
    generated_orthogonality S f R.cross, firstSystem S f R.cross, secondSystem S f R.cross,
    firstSystem_eval S f R.cross,secondSystem_eval S f R.cross,
    (fun i => (T i).trans (C i).symm), (fun i => (H i).trans (D i).symm), ?_, ?_⟩
  · rw [productAction_comp,← hT]
    exact (productAction_inverse C U).symm
  · rw [productAction_comp,← hH]
    exact (productAction_inverse D W).symm

private theorem nonempty_basis_index {M J : Type*} [Nonempty M]
    (b : Basis J ℂ (M → ℂ)) : Nonempty J := by
  by_contra! h
  letI : IsEmpty J := h
  have he : b.repr (fun _ => 1) = 0 := Subsingleton.elim _ _
  have hn : (fun _ : M => (1 : ℂ)) = 0 := b.repr.injective (he.trans (map_zero b.repr).symm)
  exact one_ne_zero (congrFun hn (Classical.choice inferInstance))

set_option maxHeartbeats 600000 in
/-- The grouped-preserver identity at each star provides the product
eigenbases needed by the reconstruction theorem. -/
noncomputable def of_grouped_preservers
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    (S : System G A) (girth : 5 ≤ G.egirth) (degree : ∀ i, 2 ≤ G.degree i)
    (U : Words X → ℂ) (W : Words Y → ℂ) (L : SiteChange (Both (X := X) (Y := Y)) A)
    (hL : S.amplitude = productAction L (group U W))
    (hBox : ∀ (i : V) (j : G.neighborSet i) (D : Module.End ℂ ((X j.val × Y j.val) → ℂ)),
      D ∈ sitePreservers G i j (group U W) ↔
      ∃ p ∈ BoxIntersection.Box (sitePreservers G i j U) (sitePreservers G i j W),
        ∀ t, D (binary _ _ t) = binary _ _ (operator p t)) :
    FactorConclusion S U W := by
  classical
  have neighbor i := (G.degree_pos_iff_exists_adj i).mp (by have := degree i; omega)
  have each (j : V) :
      ∃ (I : Set (X j → ℂ)) (J : Set (Y j → ℂ))
        (a : Basis I ℂ (X j → ℂ)) (b : Basis J ℂ (Y j → ℂ))
        (f : I × J ≃ A j) (κ : I × J → ℂ), (∀ z, κ z ≠ 0) ∧
          ∀ k z, L j (binary _ _ (a k.1 ⊗ₜ[ℂ] b k.2)) z =
            κ k * MonomialAxis.axis (f k) z := by
    obtain ⟨i,h⟩ := neighbor j
    let jj : G.neighborSet i := ⟨j, G.symm h⟩
    exact local_factor_axes S girth degree U W L hL i jj (hBox i jj)
  choose I J a b f κ hκ haxis using each
  letI (i : V) : Nonempty (I i) := nonempty_basis_index (a i)
  letI (i : V) : Nonempty (J i) := nonempty_basis_index (b i)
  exact recover_from_bases S girth neighbor U W L hL (fun i => ↥(I i)) (fun i => ↥(J i)) a b f κ hκ haxis

/-- Overall scalar choices cannot affect factor closure when there is a
vertex on which to place the scalar. -/
noncomputable def scale_first (S : System G A) (U : Words X → ℂ) (W : Words Y → ℂ)
    (c : ℂ) (hc : c ≠ 0) (R : FactorConclusion S U W) :
    FactorConclusion S (c • U) W := by
  classical
  have h (x : Words X) : (c • U) x =
      c * (∏ _ : V, (1 : ℂ)) * U (fun i => Equiv.refl (X i) (x i)) := by
    simp [Pi.smul_apply,smul_eq_mul]
  have hEqv := exact_rescaling (fun i => Equiv.refl (X i)) (c • U) U c hc
    (fun _ _ => 1) (by simp) h
  let H := Classical.choose hEqv
  have hH := Classical.choose_spec hEqv
  refine ⟨R.P,R.Q,R.cover,R.disjoint,R.cross,R.firstG,R.secondG,R.firstG_restricts,R.secondG_restricts,
    (fun i => (R.firstChange i).trans (H i)),R.secondChange,?_,R.second_eq⟩
  rw [productAction_comp,← R.first_eq,← hH]

variable [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]

/-- For arbitrary pure coefficient arrays, the actual grouped cut is
faithful before and after a local equivalence. The factor algebras
therefore tensor exactly as required for reconstruction. -/
noncomputable def raw_factor_closure (S : System G A) (girth : 5 ≤ G.egirth)
    (degree : ∀ i, 2 ≤ G.degree i) (U : Words X → ℂ) (W : Words Y → ℂ)
    (L : SiteChange (Both (X := X) (Y := Y)) A)
    (hL : S.amplitude = productAction L (group U W)) :
    FactorConclusion S U W := by
  classical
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
  have hInv : group U W = (kernel H).mulVec S.amplitude := by
    change group U W = productAction (fun i => (L i).symm) S.amplitude
    rw [hL,productAction_inverse]
  apply of_grouped_preservers S girth degree U W L hL
  intro i j D
  have hb := faithful_change G i j H F hH hF S.amplitude (group U W) hInv
    (faithful_graph G i j S girth degree)
  obtain ⟨hu,hw⟩ := faithful_split G i j U W hb
  exact grouped_mem_iff G i j U W hu hw D

/-- The factor-closure assertion for the actual normalized graph
coefficients and arbitrary pure factors up to local invertibles. -/
noncomputable def factor_closure (S : System G A) (girth : 5 ≤ G.egirth)
    (degree : ∀ i, 2 ≤ G.degree i) (U : Words X → ℂ) (W : Words Y → ℂ)
    (L : SiteChange (Both (X := X) (Y := Y)) A)
    (hL : normalized S = productAction L (group U W)) :
    FactorConclusion S U W := by
  classical
  let c := normalization A
  let U₀ : Words X → ℂ := c⁻¹ • U
  have hc : c ≠ 0 := normalization_ne_zero A
  have hs : group U₀ W = c⁻¹ • group U W := by
    funext w
    simp [U₀,group,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have he : S.amplitude = productAction L (group U₀ W) := by
    rw [hs,productAction_smul,← hL]
    funext w
    change S.amplitude w = c⁻¹ * (c * S.amplitude w)
    simp [hc]
  let r := raw_factor_closure S girth degree U₀ W L he
  have hz : c • U₀ = U := by
    unfold U₀
    rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  exact hz ▸ scale_first S U₀ W c hc r

open Classical in
/-- Group the two factors by taking the product of their independent
coefficients, putting both labels at each physical site. -/
noncomputable def groupedState
    (U : ⨂[ℂ] i, X i → ℂ) (W : ⨂[ℂ] i, Y i → ℂ) :
    ⨂[ℂ] i, (X i × Y i) → ℂ :=
  (GraphTensor.coordinates (fun i => X i × Y i)).symm
    (group (GraphTensor.coordinates X U) (GraphTensor.coordinates Y W))

open Classical in
/-- The two exact factor identifications on the original tensor products,
together with their recovered orthogonal splitting. -/
structure TensorFactorConclusion (S : System G A)
    (U : ⨂[ℂ] i, X i → ℂ) (W : ⨂[ℂ] i, Y i → ℂ) where
  algebra : FactorConclusion S (GraphTensor.coordinates X U) (GraphTensor.coordinates Y W)
  first_eq : PiTensorProduct.congr algebra.firstChange (GraphTensor.state algebra.firstG) = U
  second_eq : PiTensorProduct.congr algebra.secondChange (GraphTensor.state algebra.secondG) = W

omit [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] in
/-- Factor closure on the actual normalized tensor products, with no
assumptions on the factors other than the displayed local equivalence. -/
noncomputable def tensor_factor_closure (S : System G A) (girth : 5 ≤ G.egirth)
    (degree : ∀ i, 2 ≤ G.degree i) (U : ⨂[ℂ] i, X i → ℂ) (W : ⨂[ℂ] i, Y i → ℂ)
    (L : SiteChange (Both (X := X) (Y := Y)) A)
    (hL : PiTensorProduct.congr L (groupedState U W) = GraphTensor.state S) :
    TensorFactorConclusion S U W := by
  classical
  let u := GraphTensor.coordinates X U
  let w := GraphTensor.coordinates Y W
  have eq : normalized S = productAction L (group u w) := by
    have h := congrArg (GraphTensor.coordinates A) hL
    rw [GraphTensor.action_coordinates] at h
    simpa [groupedState,GraphTensor.state,u,w] using h.symm
  have hn : normalized S ≠ 0 := by
    intro he
    have hh := congrFun he (0 : Words A)
    exact mul_ne_zero (normalization_ne_zero A) (S.amplitude_ne_zero _) hh
  have nonzero_group : group u w ≠ 0 := by
    intro he
    apply hn
    rw [eq,he,productAction,Matrix.mulVec_zero]
  have hX (i : V) : Nonempty (X i) := by
    by_contra! h
    letI : IsEmpty (X i) := h
    apply nonzero_group
    funext p
    exact isEmptyElim (p i).1
  have hY (i : V) : Nonempty (Y i) := by
    by_contra! h
    letI : IsEmpty (Y i) := h
    apply nonzero_group
    funext p
    exact isEmptyElim (p i).2
  letI := hX
  letI := hY
  let r := factor_closure S girth degree u w L eq
  refine ⟨r,(GraphTensor.coordinates X).injective ?_,(GraphTensor.coordinates Y).injective ?_⟩
  · rw [GraphTensor.action_coordinates]
    simpa [GraphTensor.state,u] using r.first_eq.symm
  · rw [GraphTensor.action_coordinates]
    simpa [GraphTensor.state,w] using r.second_eq.symm

end CatalyticCodes.GraphFactorClosure

#print axioms CatalyticCodes.GraphFactorClosure.recover_from_bases

#print axioms CatalyticCodes.GraphFactorClosure.of_grouped_preservers

#print axioms CatalyticCodes.GraphFactorClosure.factor_closure

#print axioms CatalyticCodes.GraphFactorClosure.tensor_factor_closure

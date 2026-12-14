import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Intersections of tensor-product subspaces

The step needed for tensoring intrinsic slice-preserving operator spaces
is an intersection of rectangular subspaces. Here it is proved via exact
tensoring and quotients, without assuming any preferred basis.
-/

namespace CatalyticCodes.BoxIntersection

open TensorProduct LinearMap
open scoped TensorProduct

variable {K M N : Type*} [Field K] [AddCommGroup M] [AddCommGroup N]
  [Module K M] [Module K N]

abbrev Box (P : Submodule K M) (Q : Submodule K N) :=
  LinearMap.range (TensorProduct.mapIncl P Q)

abbrev Left (P : Submodule K M) (N : Type*) [AddCommGroup N] [Module K N] :=
  LinearMap.range (P.subtype.rTensor N)

abbrev Right (M : Type*) [AddCommGroup M] [Module K M] (Q : Submodule K N) :=
  LinearMap.range (Q.subtype.lTensor M)

theorem box_le_left (P : Submodule K M) (Q : Submodule K N) : Box P Q ≤ Left P N := by
  change LinearMap.range (TensorProduct.mapIncl P Q) ≤ LinearMap.range (TensorProduct.map P.subtype (LinearMap.id : N →ₗ[K] N))
  rw [TensorProduct.range_mapIncl, TensorProduct.range_map, Submodule.range_subtype, LinearMap.range_id]
  exact Submodule.map₂_le_map₂ le_rfl le_top

theorem box_le_right (P : Submodule K M) (Q : Submodule K N) : Box P Q ≤ Right M Q := by
  change LinearMap.range (TensorProduct.mapIncl P Q) ≤ LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[K] M) Q.subtype)
  rw [TensorProduct.range_mapIncl, TensorProduct.range_map, Submodule.range_subtype, LinearMap.range_id]
  exact Submodule.map₂_le_map₂ le_top le_rfl

theorem box_eq_inf (P : Submodule K M) (Q : Submodule K N) :
    Box P Q = Left P N ⊓ Right M Q := by
  apply le_antisymm (le_inf (box_le_left P Q) (box_le_right P Q))
  rintro z ⟨⟨w, rfl⟩, hz⟩
  have hker : Q.mkQ.lTensor M (P.subtype.rTensor N w) = 0 := by
    change P.subtype.rTensor N w ∈ LinearMap.range (Q.subtype.lTensor M) at hz
    rw [← lTensor_mkQ] at hz
    exact hz
  have hcomm :
      Q.mkQ.lTensor M (P.subtype.rTensor N w) =
        P.subtype.rTensor (N ⧸ Q) (Q.mkQ.lTensor P w) := by
    simp [LinearMap.lTensor, LinearMap.rTensor, TensorProduct.map_map]
  have hinj : Function.Injective (P.subtype.rTensor (N ⧸ Q)) :=
    Module.Flat.rTensor_preserves_injective_linearMap P.subtype P.subtype_injective
  have hz' : Q.mkQ.lTensor P w = 0 := by
    apply hinj
    rw [← hcomm, hker, map_zero]
  have hw : w ∈ Right P Q := by
    change w ∈ LinearMap.range (Q.subtype.lTensor P)
    rw [← lTensor_mkQ]
    exact hz'
  obtain ⟨v, rfl⟩ := hw
  exact ⟨v, by simp [LinearMap.lTensor, LinearMap.rTensor, TensorProduct.map_map]⟩

theorem left_inf (P P' : Submodule K M) (N : Type*) [AddCommGroup N] [Module K N] :
    Left (P ⊓ P') N = Left P N ⊓ Left P' N := by
  let f := P.mkQ.prod P'.mkQ
  have fk : f.ker = P ⊓ P' := by
    ext x
    simp [f]
  have hx : Function.Exact (P ⊓ P').subtype f := by
    rw [LinearMap.exact_iff, fk, Submodule.range_subtype]
  have hxt := Module.Flat.rTensor_exact N hx
  rw [LinearMap.exact_iff] at hxt
  change LinearMap.range ((P ⊓ P').subtype.rTensor N) =
    LinearMap.range (P.subtype.rTensor N) ⊓ LinearMap.range (P'.subtype.rTensor N)
  rw [← hxt, ← rTensor_mkQ, ← rTensor_mkQ]
  let e := TensorProduct.prodLeft K K (M ⧸ P) (M ⧸ P') N
  have hm : e.toLinearMap.comp (f.rTensor N) =
      (P.mkQ.rTensor N).prod (P'.mkQ.rTensor N) := by
    ext x y <;> rfl
  ext z
  change (f.rTensor N z = 0) ↔ (P.mkQ.rTensor N z = 0 ∧ P'.mkQ.rTensor N z = 0)
  have hz := congrArg (fun k : M ⊗[K] N →ₗ[K] _ => k z) hm
  change e (f.rTensor N z) = (_ , _) at hz
  rw [← Prod.mk_eq_zero, ← hz, e.map_eq_zero_iff]

theorem right_inf (M : Type*) [AddCommGroup M] [Module K M] (Q Q' : Submodule K N) :
    Right M (Q ⊓ Q') = Right M Q ⊓ Right M Q' := by
  let f := Q.mkQ.prod Q'.mkQ
  have fk : f.ker = Q ⊓ Q' := by
    ext x
    simp [f]
  have hx : Function.Exact (Q ⊓ Q').subtype f := by
    rw [LinearMap.exact_iff, fk, Submodule.range_subtype]
  have hxt := Module.Flat.lTensor_exact M hx
  rw [LinearMap.exact_iff] at hxt
  change LinearMap.range ((Q ⊓ Q').subtype.lTensor M) =
    LinearMap.range (Q.subtype.lTensor M) ⊓ LinearMap.range (Q'.subtype.lTensor M)
  rw [← hxt, ← lTensor_mkQ, ← lTensor_mkQ]
  let e := TensorProduct.prodRight K K M (N ⧸ Q) (N ⧸ Q')
  have hm : e.toLinearMap.comp (f.lTensor M) =
      (Q.mkQ.lTensor M).prod (Q'.mkQ.lTensor M) := by
    ext x y <;> rfl
  ext z
  change (f.lTensor M z = 0) ↔ (Q.mkQ.lTensor M z = 0 ∧ Q'.mkQ.lTensor M z = 0)
  have hz := congrArg (fun k : M ⊗[K] N →ₗ[K] _ => k z) hm
  change e (f.lTensor M z) = (_ , _) at hz
  rw [← Prod.mk_eq_zero, ← hz, e.map_eq_zero_iff]

/-- Inside the tensor product of the ambient vector spaces,
rectangular subspaces intersect slot by slot. -/
theorem box_inf (P P' : Submodule K M) (Q Q' : Submodule K N) :
    Box P Q ⊓ Box P' Q' = Box (P ⊓ P') (Q ⊓ Q') := by
  rw [box_eq_inf, box_eq_inf, box_eq_inf, left_inf, right_inf]
  ac_rfl

section Pullback

variable {M' N' : Type*} [AddCommGroup M'] [AddCommGroup N'] [Module K M'] [Module K N']

theorem box_map (f : M →ₗ[K] M') (g : N →ₗ[K] N')
    (P : Submodule K M) (Q : Submodule K N) :
    (Box P Q).map (TensorProduct.map f g) = Box (P.map f) (Q.map g) := by
  change (LinearMap.range (TensorProduct.map P.subtype Q.subtype)).map (TensorProduct.map f g) =
    LinearMap.range (TensorProduct.mapIncl (P.map f) (Q.map g))
  rw [← LinearMap.range_comp, ← TensorProduct.map_comp,
    TensorProduct.range_map, TensorProduct.range_mapIncl, LinearMap.range_comp,
    LinearMap.range_comp, Submodule.range_subtype, Submodule.range_subtype]

/-- For injective restriction maps into the spaces of local actions on a
slice, a tensor action preserves the two-factor slice exactly on the
tensor of the two individual preserving spaces. -/
theorem box_comap (f : M →ₗ[K] M') (g : N →ₗ[K] N')
    (hf : Function.Injective f) (hg : Function.Injective g)
    (S : Submodule K M') (T : Submodule K N') :
    (Box S T).comap (TensorProduct.map f g) = Box (S.comap f) (T.comap g) := by
  apply Submodule.map_injective_of_injective (TensorProduct.map_injective_of_flat_flat f g hf hg)
  rw [Submodule.map_comap_eq, box_map, Submodule.map_comap_eq, Submodule.map_comap_eq]
  have hr : LinearMap.range (TensorProduct.map f g) = Box (LinearMap.range f) (LinearMap.range g) := by
    change LinearMap.range (TensorProduct.map f g) =
      LinearMap.range (TensorProduct.mapIncl (LinearMap.range f) (LinearMap.range g))
    rw [TensorProduct.range_map, TensorProduct.range_mapIncl]
  rw [hr, box_inf]

end Pullback

end CatalyticCodes.BoxIntersection

#print axioms CatalyticCodes.BoxIntersection.box_inf
#print axioms CatalyticCodes.BoxIntersection.box_comap

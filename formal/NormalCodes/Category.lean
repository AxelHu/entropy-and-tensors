import NormalCodes.Diagram
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types.Basic
open CategoryTheory

/-! # A natural isomorphism of set-valued functors -/
namespace NormalCodes
universe u

abbrev Normals (F : Type u) [Group F] := {K : Subgroup F // K.Normal}

variable (G : Type u) [Group G]

/-- The diagram of all normal quotients, forgetting the group operations. -/
def quotients : Normals G ⥤ Type u where
  obj K := G ⧸ K.val
  map {K L} f := asHom (@NormalCodes.forget G _ K.val L.val K.property L.property (leOfHom f))
  map_id K := by
    apply types_ext
    intro y
    haveI := K.property
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K.val y
    rfl
  map_comp {K L M} f g := by
    apply types_ext
    intro y
    haveI := K.property
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K.val y
    rfl

variable {G}
variable (A : ∀ q : Primes G, Sylow q.val G)

/-- The product of the primary quotient diagrams. -/
def primaries : Normals G ⥤ Type u where
  obj K := Primary A K.val
  map {K L} f := asHom (@forgetPrimary G _ _ _ A K.val L.val K.property L.property (leOfHom f))
  map_id K := by
    apply types_ext
    intro y
    haveI := K.property
    obtain ⟨x,rfl⟩ := project_surjective A K.val y
    rfl
  map_comp {K L M} f g := by
    apply types_ext
    intro y
    haveI := K.property
    obtain ⟨x,rfl⟩ := project_surjective A K.val y
    rfl

/-- A natural isomorphism exists. Its naturality is in the normal
quotient, not in the ambient group. -/
theorem natIso [Finite G] : Nonempty (primaries A ≅ quotients G) := by
  obtain ⟨_,d,_,h⟩ := (simultaneous A).diagram
  refine ⟨NatIso.ofComponents (fun K => (d K.val K.property).toIso) ?_⟩
  intro K L f
  apply types_ext
  intro x
  exact (h K.val L.val K.property L.property (leOfHom f) x).symm

end NormalCodes

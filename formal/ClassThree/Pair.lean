import ClassThree.Frame
import ClassThree.Double

/-! # Embeddings of the two error groups into a common Hom group -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G L : Type*} [Group G] [Low G] [CommGroup L] {A B C D : Subgroup G}

omit [Low G] in
def braid (A : Subgroup G) (Z : L →* G) : Shelf A →* L →* center G :=
  MonoidHom.mk' (fun a : Shelf A => MonoidHom.mk'
    (fun t : L => (⟨⁅a.val,Z t⁆,second_iff.mp a.property.2 _⟩ : center G)) (by
      intro x y
      apply Subtype.ext
      exact (congrArg (fun z => ⁅a.val,z⁆) (map_mul Z x y)).trans
        (cpair (second_iff.mp a.property.2 (Z y)))))
    (by
      intro a b
      apply MonoidHom.ext
      intro y
      apply Subtype.ext
      exact cpair' (a := a.val) (second_iff.mp b.property.2 (Z y)))

omit [Low G] in
lemma braid_inj (Z : L →* G) (ca : Clear A) (gen : (B ⊓ C) ⊔ A = ⊤)
    (surj : ∀ g ∈ B ⊓ C, ∃ t, Z t = g) : Function.Injective (braid A Z) := by
  intro a b e
  have hz : braid A Z (a / b) = 1 := by rw [map_div, div_eq_one]; exact e
  let d := a / b
  have hi : ∀ x ∈ B ⊓ C, Commute d.val ((MonoidHom.id G) x) := by
    intro x hx
    obtain ⟨t,rfl⟩ := surj x hx
    exact commutatorElement_eq_one_iff_commute.mp (congrArg Subtype.val
      (DFunLike.congr_fun hz t))
  have hall := extend (MonoidHom.id G) gen hi (fun _ hx => guard ca d.property.1 d.property.2 hx)
  exact div_eq_one.mp (Subtype.ext (ca d.val d.property.1
    (mem_center_iff.mpr fun x => (hall x).symm.eq)))

namespace Frame
omit [Low G]
variable (s : Frame A B C D L)

def f (x : L) := braid A s.Z (s.u.a x)
def g (x : L) := (braid B s.Y (s.v.a x))⁻¹

lemma fe (x t : L) : (s.f x t).val = ⁅(s.u.a x).val,s.Z t⁆ := rfl
lemma ge (x t : L) : (s.g x t).val = ⁅(s.v.a x).val,s.Y t⁆⁻¹ := rfl

lemma inj1 [Finite G] : Function.Injective (braid A s.Z) :=
  braid_inj s.Z s.h.ca s.h.toTight.left.acb s.v.sy

lemma inj2 [Finite G] : Function.Injective (braid B s.Y) :=
  braid_inj s.Y s.h.cb s.h.acb s.u.sy

end Frame
end ClassThree

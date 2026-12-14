import PowerCover.Fiber
import Mathlib.GroupTheory.RegularWreathProduct

/-! Base change of regular wreath products and the extension embedding. -/
namespace PowerCover
open RegularWreathProduct
variable {K L H A : Type*} [Group K] [Group L] [Group A]

def wreath (A : Type*) [Group A] (f : K →* L) : K ≀ᵣ A →* L ≀ᵣ A :=
  MonoidHom.mk' (fun w => ⟨f ∘ w.left,w.right⟩) (by
    intro x y
    exact RegularWreathProduct.ext (funext (fun _ => map_mul f _ _)) rfl)

theorem wreath_onto (A : Type*) [Group A] {f : K →* L} (hf : Function.Surjective f) :
    Function.Surjective (wreath A f) := by
  intro x
  choose g hg using fun a => hf (x.left a)
  exact ⟨⟨g,x.right⟩, RegularWreathProduct.ext (funext hg) rfl⟩

def proj (K A : Type*) [Group K] [Group A] : K ≀ᵣ A →* A := rightHom

def base : (proj K A).ker →* (A → K) :=
  MonoidHom.mk' (fun w => w.val.left) (by
    intro x y
    have e : x.val.right = 1 := x.property
    change (x.val*y.val).left = x.val.left*y.val.left
    simp [mul_left,e])

lemma base_inj : Function.Injective (base (K := K) (A := A)) :=
  fun x y h => Subtype.ext (RegularWreathProduct.ext h
    ((show x.val.right = 1 from x.property).trans (show y.val.right = 1 from y.property).symm))

lemma base_laws {s : List ℕ} (h : Laws s K) : Laws s (proj K A).ker :=
  pull base base_inj (power h A)

end PowerCover

import ClassThree.Group

/-! A layer between the commutator and the center. -/
noncomputable section
namespace QuadraticTPP
open Subgroup QuotientGroup ClassThree
open scoped commutatorElement
variable {G : Type*} [Group G]

structure Layer (G : Type*) [Group G] where
  W : Subgroup G
  hi : W ≤ center G
  lo : ∀ x y : G, ⁅x,y⁆ ∈ W

namespace Layer
variable (s : Layer G)

instance : s.W.Normal where
  conj_mem x hx y := by
    rw [(toCenter (s.hi hx) y).symm.eq, mul_inv_cancel_right]
    exact hx

instance : CommGroup s.W where
  mul_comm x y := Subtype.ext (toCenter (s.hi x.property) y.val).eq

instance : CommGroup (G ⧸ s.W) where
  mul_comm := by
    intro a b
    obtain ⟨x,rfl⟩ := mk'_surjective s.W a
    obtain ⟨y,rfl⟩ := mk'_surjective s.W b
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact eq_one_iff _ |>.mpr (s.lo x y)

abbrev π := mk' s.W
def c (x y : G) : s.W := ⟨⁅x,y⁆, s.lo x y⟩
lemma center (x : s.W) (y : G) : Commute x.val y := toCenter (s.hi x.property) _
lemma shuffle (x y : G) : x*y = (s.c x y).val * (y*x) := by
  simp only [c, commutatorElement_def]
  group
lemma cRight (x y z : G) : s.c x (y*z) = s.c x y * s.c x z :=
  Subtype.ext (cpair (s.hi (s.lo x z)))
lemma cLeft (x y z : G) : s.c (x*y) z = s.c x z * s.c y z :=
  Subtype.ext (cpair' (s.hi (s.lo y z)))
lemma c_move {x y : G} (h : s.π x = s.π y) (t : G) : s.c x t = s.c y t := by
  have hh : x*y⁻¹ ∈ s.W := by
    rw [← QuotientGroup.eq_one_iff]
    change s.π _ = _
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hk : s.c (x*y⁻¹) t = 1 := Subtype.ext
    (commutatorElement_eq_one_iff_commute.mpr (toCenter (s.hi hh) t))
  rw [← one_mul (s.c y t), ← hk, ← s.cLeft, inv_mul_cancel_right]

end Layer
end QuadraticTPP

import ClassThree.Triple

/-! # The three independent axes force the second center to be the derived group -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Low G] {A B C D : Subgroup G}

lemma derived : commutator G ≤ second G := commutator_le.mpr (fun x _ y _ => low x y)

lemma hide {x : G} (h : x ∈ A) : π A x = 1 := kill.mpr (base A h)

lemma hide' (A : Subgroup G) {x : G} (h : x ∈ second G) : π A x = 1 :=
  kill.mpr (sec _ h)

namespace Minimal
variable [Finite G] (h : Minimal A B C D)
include h

lemma der : second G ≤ commutator G := by
  intro g hg
  let f := Abelianization.of (G := G)
  have hv := mem_map_of_mem f (h.axes.symm ▸ mem_top g :
    g ∈ (A ⊓ B) ⊔ (A ⊓ C) ⊔ (B ⊓ C))
  rw [Subgroup.map_sup,Subgroup.map_sup] at hv
  obtain ⟨v,hv,_,⟨z,hz,rfl⟩,ev⟩ := mem_sup_of_normal_right.mp hv
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := mem_sup_of_normal_right.mp hv
  have ds : x*y*z / g ∈ commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_div,map_mul,map_mul,div_eq_one]
    exact ev
  have hs := (second G).mul_mem (derived ds) hg
  rw [div_mul_cancel] at hs
  have cx := hide' C hs
  rw [map_mul,map_mul,hide hy.2,hide hz.2,mul_one,mul_one] at cx
  have ex : x = 1 := h.tri.unique hx (one_mem _) (by rw [map_one,cx])
  rw [ex,one_mul] at hs
  have cy := hide' B hs
  rw [map_mul,hide hz.1,mul_one] at cy
  have ey : y = 1 := h.cross.unique hy (one_mem _) (by rw [map_one,cy])
  rw [ey,one_mul] at hs
  have ez := pair_sec h.cb h.cc h.toTight.left.ac hz hs
  rw [ex,ey,ez,one_mul,one_mul,one_div] at ds
  exact (commutator G).inv_mem_iff.mp ds

lemma secComm {x y : G} (hx : x ∈ second G) (hy : y ∈ second G) :
    Commute x y := gone hx (h.der hy)

lemma price :
    Nat.card (A ⊓ B : Subgroup G) * Nat.card (A ⊓ C : Subgroup G) *
      Nat.card (A ⊓ second G : Subgroup G) ≤ Nat.card A := by
  let t : ((A ⊓ B : Subgroup G) × (A ⊓ C : Subgroup G)) ×
      (A ⊓ second G : Subgroup G) → A :=
    fun a => ⟨a.1.1.val * a.1.2.val * a.2.val,
      A.mul_mem (A.mul_mem a.1.1.property.1 a.1.2.property.1) a.2.property.1⟩
  rw [← Nat.card_prod,← Nat.card_prod]
  apply Nat.card_le_card_of_injective t
  rintro ⟨⟨x,y⟩,u⟩ ⟨⟨x',y'⟩,u'⟩ e
  have r : x.val*y.val*u.val = x'.val*y'.val*u'.val := congrArg Subtype.val e
  have s := congrArg (π C) r
  rw [map_mul,map_mul,map_mul,map_mul,hide y.property.2,hide y'.property.2,
    hide' C u.property.2,hide' C u'.property.2,mul_one,mul_one,mul_one,mul_one] at s
  have ex : x = x' := Subtype.ext (h.tri.unique x.property x'.property s)
  subst x'
  have s := congrArg (π B) r
  simp only [map_mul,hide x.property.2,hide' B u.property.2,hide' B u'.property.2,
    one_mul,mul_one] at s
  have ey : y = y' := Subtype.ext (h.cross.unique y.property y'.property s)
  subst y'
  have eu : u = u' := Subtype.ext (mul_left_cancel r)
  rw [eu]

end Minimal
end ClassThree

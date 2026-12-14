import ClassThree.Price

/-! # Common coordinates and the five axes -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G L : Type*} [Group G] [Low G] [CommGroup L] {A B C D : Subgroup G}

noncomputable def Tri.leg (h : Tri A B C) : G ⧸ plane C →* G :=
  (A ⊓ B : Subgroup G).subtype.comp h.axis.symm.toMonoidHom

lemma Tri.leg_mem (h : Tri A B C) (x) : h.leg x ∈ A ⊓ B :=
  (h.axis.symm x).property

lemma Tri.leg_id (h : Tri A B C) (x) : π C (h.leg x) = x :=
  h.axis.apply_symm_apply x

lemma Tri.leg_surj (h : Tri A B C) (g : G) (hg : g ∈ A ⊓ B) : ∃ x, h.leg x = g :=
  ⟨π C g,h.unique (h.leg_mem _) hg (h.leg_id _)⟩

abbrev Shelf (A : Subgroup G) : Subgroup G := A ⊓ second G

structure Wing (A C D : Subgroup G) (X Y P : L →* G) where
  ca : Clear A
  ax : ∀ x, X x ∈ A
  ay : ∀ x, Y x ∈ A ⊓ C
  ap : ∀ x, P x ∈ A ⊓ D
  sy : ∀ g ∈ A ⊓ C, ∃ x, Y x = g
  iy : Function.Injective Y
  a : L → Shelf A
  lift : ∀ x, P x = X x * (Y x)⁻¹ * (a x).val

structure Frame (A B C D : Subgroup G) (L : Type*) [CommGroup L] where
  h : Minimal A B C D
  X : L →* G
  Y : L →* G
  Z : L →* G
  P : L →* G
  Q : L →* G
  u : Wing A C D X Y P
  v : Wing B C D X Z Q

variable [Finite G]

noncomputable def wing (t : Tri A C D) (s : Tri A D C)
    (X : G ⧸ plane D →* G) (hx : ∀ x, X x ∈ A) (hd : ∀ x, π D (X x) = x) :
    Wing A C D X t.leg (s.leg.comp ((π C).comp X)) := by
  let P := s.leg.comp ((π C).comp X)
  have hp (x) : P x ∈ A ⊓ D := s.leg_mem _
  let a := fun x => (X x * (t.leg x)⁻¹)⁻¹ * P x
  have asub (x) : a x ∈ Shelf A := by
    have r := t.leg_mem x
    have e : a x ∈ A := A.mul_mem (A.inv_mem
      (A.mul_mem (hx x) (A.inv_mem r.1))) (hp x).1
    refine ⟨e,t.triple (base A e) (kill.mp ?_) (kill.mp ?_)⟩
    · have pc : π C (P x) = π C (X x) := s.leg_id _
      simp only [a,map_mul,map_inv,hide r.2,pc,inv_one,mul_one,inv_mul_cancel]
    · simp only [a,map_mul,map_inv,hd,t.leg_id,hide (hp x).2,
        mul_inv_cancel,inv_one,mul_one]
  refine ⟨t.ca,hx,t.leg_mem,hp,t.leg_surj,fun x y e => ?_,fun x => ⟨a x,asub x⟩,?_⟩
  · simpa only [t.leg_id] using congrArg (π D) e
  · intro x
    change P x = X x * (t.leg x)⁻¹ * a x
    unfold a; rw [mul_inv_cancel_left]

noncomputable def Minimal.frame (h : Minimal A B C D) : Frame A B C D (G ⧸ plane D) :=
  { h := h, X := h.right.tri.leg, Y := h.outer.leg, Z := h.left.outer.leg,
    P := h.right.outer.leg.comp ((π C).comp h.right.tri.leg),
    Q := h.left.right.outer.leg.comp ((π C).comp h.right.tri.leg),
    u := wing h.outer h.right.outer _ (fun x => (h.right.tri.leg_mem x).1) h.right.tri.leg_id,
    v := wing h.left.outer h.left.right.outer _ (fun x => (h.right.tri.leg_mem x).2)
      h.right.tri.leg_id }

end ClassThree

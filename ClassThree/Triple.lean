import ClassThree.Center

/-! # Three planes have trivial common image modulo the second center -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G : Type*} [Group G] {A B C D : Subgroup G}

/-- A triangle with distinguished base AB. -/
structure Tri (A B C : Subgroup G) : Prop where
  ca : Clear A
  cb : Clear B
  cc : Clear C
  ab : A ⊔ B = ⊤
  ac : A ⊔ C = ⊤
  bc : B ⊔ C = ⊤
  abc : (A ⊓ B) ⊔ C = ⊤

lemma Tri.flip (h : Tri A B C) : Tri B A C :=
  ⟨h.cb,h.ca,h.cc,by rw [sup_comm]; exact h.ab,h.bc,h.ac,by rw [inf_comm]; exact h.abc⟩

lemma Minimal.tri [Finite G] (h : Minimal A B C D) : Tri A B C :=
  ⟨h.ca,h.cb,h.cc,h.ab,h.ac,h.toTight.left.ac,h.abc⟩

lemma Minimal.cross [Finite G] (h : Minimal A B C D) : Tri A C B :=
  ⟨h.ca,h.cc,h.cb,h.ac,h.ab,by rw [sup_comm]; exact h.toTight.left.ac,h.acb⟩

lemma Minimal.outer [Finite G] (h : Minimal A B C D) : Tri A C D :=
  ⟨h.ca,h.cc,h.cd',h.ac,h.toTight.right.ac,h.cd,h.acd⟩

variable [Low G]
abbrev π (A : Subgroup G) := QuotientGroup.mk' (plane A)

lemma kill {x : G} : π A x = 1 ↔ x ∈ plane A := QuotientGroup.eq_one_iff _

lemma killred (G : Type*) [Group G] {x : G} : red G x = 1 ↔ x ∈ center G :=
  QuotientGroup.eq_one_iff _

namespace Tri
lemma decomp (h : Tri A B C) (x : G) : ∃ u ∈ A ⊓ B, ∃ v ∈ plane C, u*v = x := by
  have t : (A ⊓ B) ⊔ plane C = ⊤ :=
    top_unique (h.abc ▸ sup_le_sup_left (base C) _)
  exact mem_sup_of_normal_right.mp (t.symm ▸ mem_top x)

lemma half (h : Tri A B C) {x : G}
    (ha : x ∈ plane A) (hb : x ∈ plane B) (hc : x ∈ plane C)
    (y : G) (hy : y ∈ A) : Commute (red G x) (red G y) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h.decomp y
  have ev : v ∈ A := (A.mul_mem_cancel_left hu.1).mp hy
  rw [map_mul]
  exact (pair_plane h.ca h.cb h.ab ⟨ha,hb⟩ ⟨base _ hu.1,base _ hu.2⟩).mul_right
    (pair_plane h.ca h.cc h.ac ⟨ha,hc⟩ ⟨base _ ev,hv⟩)

lemma triple (h : Tri A B C) {x : G}
    (ha : x ∈ plane A) (hb : x ∈ plane B) (hc : x ∈ plane C) : x ∈ second G := by
  have H := extend (a' := red G x) (red G) h.ab (h.half ha hb hc) (h.flip.half hb ha hc)
  apply second_iff.mpr
  intro y
  apply (killred G).mp
  rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
  exact H y

lemma unique (h : Tri A B C) {x y : G} (hx : x ∈ A ⊓ B) (hy : y ∈ A ⊓ B)
    (he : π C x = π C y) : x = y := by
  have ht := (A ⊓ B : Subgroup G).div_mem hx hy
  have hp : x/y ∈ plane C := QuotientGroup.eq_iff_div_mem.mp he
  exact div_eq_one.mp (pair_sec h.ca h.cb h.ab ht
    (h.triple (base _ ht.1) (base _ ht.2) hp))

noncomputable def axis (h : Tri A B C) : (A ⊓ B : Subgroup G) ≃* G ⧸ plane C :=
  MulEquiv.ofBijective ((π C).comp (A ⊓ B : Subgroup G).subtype) (by
    constructor
    · exact fun x y he => Subtype.ext (h.unique x.property y.property he)
    · intro z
      obtain ⟨x,rfl⟩ := mk'_surjective (plane C) z
      obtain ⟨u,hu,v,hv,rfl⟩ := h.decomp x
      exact ⟨⟨u,hu⟩,by rw [map_mul,kill.mpr hv,mul_one]; rfl⟩)

lemma card (h : Tri A B C) : Nat.card (A ⊓ B : Subgroup G) = Nat.card (G ⧸ plane C) :=
  Nat.card_congr h.axis.toEquiv

end Tri
end ClassThree

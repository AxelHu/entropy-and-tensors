import NetworkKernels.Preservation
import Mathlib.Algebra.Module.ZMod

/-! # From elementary layers to an arrangement of prime-field subspaces -/
namespace NetworkKernels
open Subgroup
universe u
variable {G : Type u} [Group G] [Finite G] {p : ℕ}

private theorem spacesAux {H : Type u} [CommGroup H] [Module (ZMod p) (Additive H)]
    [Finite H] :
    ∃ (e : Subgroup H ≃o Submodule (ZMod p) (Additive H)),
       ∀ N, (e N).toAddSubgroup.index = N.index := by
  let e := (Subgroup.toAddSubgroup (G := H)).trans
    (AddSubgroup.toZModSubmodule p (M := Additive H))
  refine ⟨e,?_⟩
  intro N
  apply Nat.mul_right_cancel (show 0 < Nat.card N from Nat.card_pos)
  exact ((e N).toAddSubgroup.index_mul_card).trans N.index_mul_card.symm

theorem Elementary.spaces (he : Elementary p G) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
       (_ : Finite V) (e : Subgroup G ≃o Submodule (ZMod p) V),
       Nat.card V = Nat.card G ∧ ∀ N, (e N).toAddSubgroup.index = N.index := by
  letI : CommGroup G := { ‹Group G› with mul_comm := he.1 }
  letI : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule (n := p) (G := Additive G) (by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact he.2 _)
  obtain ⟨e,hi⟩ := spacesAux (p := p) (H := G)
  exact ⟨Additive G,inferInstance,inferInstance,inferInstance,e,rfl,hi⟩

/-- Subspace kernels for all mixed prime-field layers. -/
structure Layer (G : Type u) [Group G] where
  p : ℕ
  prime : p.Prime
  V : Type u
  add : AddCommGroup V
  finite : Finite V
  smul : @Module (ZMod p) V _ add.toAddCommMonoid
  kernel : Subgroup G → @Submodule (ZMod p) V _ add.toAddCommMonoid smul

attribute [instance] Layer.add Layer.finite Layer.smul

noncomputable def Layer.size (L : Layer G) (N : Subgroup G) : ℕ :=
  (L.kernel N).toAddSubgroup.index

omit [Finite G] in
def Compatible (B : Subgroup G) (L : Layer G) : Prop :=
  Nat.card L.V = Nat.card B ∧
  (∀ N, L.size N = (N.subgroupOf B).index) ∧
  (∃ e : Subgroup B ≃o Submodule (ZMod L.p) L.V,
    ∀ N, L.kernel N = e (N.subgroupOf B))

lemma to_layer (B : Subgroup G) (hp : p.Prime) (hb : Elementary p B) :
    ∃ L : Layer G, Compatible B L := by
  obtain ⟨V,add,smul,fin,e,hv,hi⟩ := hb.spaces
  exact ⟨⟨p,hp,V,add,fin,smul,fun N => e (N.subgroupOf B)⟩,
    hv,fun N => hi _,e,fun _ => rfl⟩

end NetworkKernels

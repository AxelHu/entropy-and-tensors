import ClassThree.Fibers

/-! # The cyclic count gives the missing factor in Ingleton -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G L : Type*} [Group G] [Low G] [CommGroup L] {A B C D : Subgroup G}


lemma Frame.bound [Finite G] [Finite L] (s : Frame A B C D L) :
    Nat.card L ≤ Nat.card (Shelf A) * Nat.card (Shelf B) * Nat.card (C ⊓ D : Subgroup G) := by
  obtain ⟨J,V,he,hm,hz,hn⟩ :=
    doubleCut s.f s.g s.sym s.cyclic (braid A s.Z).range (braid B s.Y).range
      (fun x => ⟨s.u.a x,rfl⟩) (fun x => (braid B s.Y).range.inv_mem ⟨s.v.a x,rfl⟩)
  have r1 : Nat.card (braid A s.Z).range = Nat.card (Shelf A) :=
    (Nat.card_congr (Equiv.ofInjective _ s.inj1)).symm
  have r2 : Nat.card (braid B s.Y).range = Nat.card (Shelf B) :=
    (Nat.card_congr (Equiv.ofInjective _ s.inj2)).symm
  rw [r1,r2] at hn
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card V from Nat.card_pos)
  calc
    _ ≤ _ := hn
    _ ≤ _ := Nat.mul_le_mul_right _ (s.fibers J V he hm hz)
    _ = _ := by ring

lemma Minimal.ingleton [Finite G] (h : Minimal A B C D) : Ing A B C D := by
  have hp := h.price
  have hq := h.left.price
  have ha := h.frame.bound
  have eq : Nat.card (G ⧸ plane C) = Nat.card (G ⧸ plane D) :=
    h.tri.card.symm.trans h.right.tri.card
  rw [h.right.tri.card,h.outer.card] at hp
  rw [inf_comm B A,h.right.tri.card,h.left.outer.card] at hq
  unfold Ing
  rw [h.right.tri.card,h.outer.card,h.right.outer.card,h.left.outer.card,
    h.left.right.outer.card,eq]
  let n := Nat.card (G ⧸ plane D)
  calc
    _ = n * (n * n * n * n) := by unfold n; ring
    _ ≤ _ := Nat.mul_le_mul_right (n * n * n * n) ha
    _ = (n * n * Nat.card (Shelf A)) * (n * n * Nat.card (Shelf B)) *
        Nat.card (C ⊓ D : Subgroup G) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hq)
    _ ≤ _ := by
      have i : 1 ≤ Nat.card (A ⊓ B ⊓ C : Subgroup G) := Nat.card_pos
      have j : 1 ≤ Nat.card (A ⊓ B ⊓ D : Subgroup G) := Nat.card_pos
      exact le_trans (Nat.le_mul_of_pos_right _ i) (Nat.le_mul_of_pos_right _ j)

end ClassThree

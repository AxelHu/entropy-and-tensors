import ClassThree.Fibers

/-! # The cyclic count gives the missing factor in Ingleton -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G L : Type*} [Group G] [Low G] [CommGroup L] {A B C D : Subgroup G}


lemma Frame.strictBound [Finite G] [Finite L] (s : Frame A B C D L) :
    Nat.card L ≤ Nat.card (Shelf A) * Nat.card (Shelf B) * Nat.card (C ⊓ D : Subgroup G) ∧
    (Nat.card (Shelf A) * Nat.card (Shelf B) * Nat.card (C ⊓ D : Subgroup G) ≤ Nat.card L →
      Fill A B C D) := by
  obtain ⟨J,V,he,hm,hz,hn⟩ :=
    doubleCut s.f s.g s.sym s.cyclic (braid A s.Z).range (braid B s.Y).range
      (fun x => ⟨s.u.a x,rfl⟩) (fun x => (braid B s.Y).range.inv_mem ⟨s.v.a x,rfl⟩)
  have r1 : Nat.card (braid A s.Z).range = Nat.card (Shelf A) :=
    (Nat.card_congr (Equiv.ofInjective _ s.inj1)).symm
  have r2 : Nat.card (braid B s.Y).range = Nat.card (Shelf B) :=
    (Nat.card_congr (Equiv.ofInjective _ s.inj2)).symm
  rw [r1,r2] at hn
  obtain ⟨hj,hf⟩ := s.fibers J V he hm hz
  have k : 0 < Nat.card (Shelf A) * Nat.card (Shelf B) := Nat.mul_pos Nat.card_pos Nat.card_pos
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card V from Nat.card_pos)
    calc
      _ ≤ _ := hn
      _ ≤ _ := Nat.mul_le_mul_right _ hj
      _ = _ := by ring
  · intro hs
    apply hf
    apply Nat.le_of_mul_le_mul_right _ k
    calc
      _ = Nat.card (Shelf A) * Nat.card (Shelf B) * Nat.card (C ⊓ D : Subgroup G) *
            Nat.card V := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs
      _ ≤ _ := hn

lemma Frame.bound [Finite G] [Finite L] (s : Frame A B C D L) :
    Nat.card L ≤ Nat.card (Shelf A) * Nat.card (Shelf B) * Nat.card (C ⊓ D : Subgroup G) :=
  s.strictBound.1

lemma Minimal.forced [Finite G] (h : Minimal A B C D) (u : 0 ≤ score A B C D) :
    Fill A B C D := by
  have hp := h.price
  have hq := h.left.price
  have eq : Nat.card (G ⧸ plane C) = Nat.card (G ⧸ plane D) :=
    h.tri.card.symm.trans h.right.tri.card
  rw [h.right.tri.card,h.outer.card] at hp
  rw [inf_comm B A,h.right.tri.card,h.left.outer.card] at hq
  have p5 (v w x y z : Subgroup G) :
      0 < (Nat.card v : ℝ) * Nat.card w * Nat.card x * Nat.card y * Nat.card z :=
    mul_pos (mul_pos (mul_pos (mul_pos (pos v) (pos w)) (pos x)) (pos y)) (pos z)
  have t (v w x y z : Subgroup G) :
      Real.log ((Nat.card v : ℝ) * Nat.card w * Nat.card x * Nat.card y * Nat.card z) =
        wt v + wt w + wt x + wt y + wt z := by
    unfold wt
    have p := (pos v).ne'
    have q := mul_ne_zero p (pos w).ne'
    have r := mul_ne_zero q (pos x).ne'
    rw [Real.log_mul (mul_ne_zero r (pos y).ne') (pos z).ne',
      Real.log_mul r (pos y).ne',Real.log_mul q (pos x).ne',Real.log_mul p (pos w).ne']
  have x := (Real.log_le_log_iff (p5 A B (C ⊓ D) (A ⊓ B ⊓ C) (A ⊓ B ⊓ D))
    (p5 (A ⊓ B) (A ⊓ C) (A ⊓ D) (B ⊓ C) (B ⊓ D))).mp
    (by rw [t,t]; unfold score at u; linarith only [u])
  norm_cast at x
  rw [h.right.tri.card,h.outer.card,h.right.outer.card,h.left.outer.card,
    h.left.right.outer.card,eq] at x
  let n := Nat.card (G ⧸ plane D)
  have v : 0 < n := Nat.card_pos
  have i : 1 ≤ Nat.card (A ⊓ B ⊓ C : Subgroup G) := Nat.card_pos
  have j : 1 ≤ Nat.card (A ⊓ B ⊓ D : Subgroup G) := Nat.card_pos
  apply h.frame.strictBound.2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n*n*n*n from Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos v v) v) v)
  calc
    _ = (n * n * Nat.card (Shelf A)) * (n * n * Nat.card (Shelf B)) *
        Nat.card (C ⊓ D : Subgroup G) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hq)
    _ ≤ _ := Nat.le_mul_of_pos_right _ i
    _ ≤ _ := Nat.le_mul_of_pos_right _ j
    _ ≤ _ := x
    _ = _ := by unfold n; ring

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

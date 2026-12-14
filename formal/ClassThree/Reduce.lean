import ClassThree.Generate
import ClassThree.Saturate
import ClassThree.Group

/-! # Reduction to a section-minimal violation -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {A B C D : Subgroup G}

def Clear (A : Subgroup G) := ∀ a ∈ A, a ∈ center G → a = 1

structure Minimal (A B C D : Subgroup G) : Prop extends Tight A B C D where
  ca : Clear A
  cb : Clear B
  cc : Clear C
  cd' : Clear D

lemma Minimal.left (h : Minimal A B C D) : Minimal B A C D :=
  ⟨h.toTight.left,h.cb,h.ca,h.cc,h.cd'⟩

lemma Minimal.right (h : Minimal A B C D) : Minimal A B D C :=
  ⟨h.toTight.right,h.ca,h.cb,h.cd',h.cc⟩

variable [Low G]

theorem subLow (M : Subgroup G) : Low M := by
  constructor
  intro x y
  apply second_iff.mpr
  intro z
  apply mem_center_iff.mpr
  intro w
  apply Subtype.ext
  exact mem_center_iff.mp (second_iff.mp (low x.val y.val) z.val) w.val

theorem quoLow (N : Subgroup G) [N.Normal] : Low (G ⧸ N) := by
  constructor
  intro x y
  apply second_iff.mpr
  intro z
  apply mem_center_iff.mpr
  intro w
  obtain ⟨a,rfl⟩ := mk'_surjective N x
  obtain ⟨b,rfl⟩ := mk'_surjective N y
  obtain ⟨c,rfl⟩ := mk'_surjective N z
  obtain ⟨d,rfl⟩ := mk'_surjective N w
  rw [← map_commutatorElement, ← map_commutatorElement,← map_mul,← map_mul]
  exact congrArg _ (mem_center_iff.mp (second_iff.mp (low a b) c) d)

variable [Finite G]

def Holds (G : Type u) [Group G] := ∀ A B C D : Subgroup G, Ing A B C D

def Smaller (G : Type u) := ∀ (X : Type u) [Group X] [Finite X] [Low X],
    Nat.card X < Nat.card G → Holds X

omit [Low G] [Finite G] in
theorem sub_score (M : Subgroup G) :
    score (A.subgroupOf M) (B.subgroupOf M) (C.subgroupOf M) (D.subgroupOf M) =
      score (A ⊓ M) (B ⊓ M) (C ⊓ M) (D ⊓ M) := by
  have eq (X : Subgroup G) : wt (X.subgroupOf M) = wt (X ⊓ M) := by
    unfold wt; rw [within]
  have meet (X Y : Subgroup G) :
      X.subgroupOf M ⊓ Y.subgroupOf M = (X ⊓ Y).subgroupOf M := rfl
  have step (X Y : Subgroup G) : X ⊓ M ⊓ (Y ⊓ M) = (X ⊓ Y) ⊓ M := by
    rw [inf_inf_inf_comm, inf_idem]
  unfold score
  simp only [meet,eq,step]

theorem mkTight (h : Smaller G) (bad : 0 < score A B C D) : Tight A B C D := by
  refine ⟨?_⟩
  intro M hp
  by_contra hn
  have hm : Nat.card M < Nat.card G := lt_of_not_ge (fun h => hn (eq_top_of_le_card M h))
  haveI := subLow M
  have hh := (ing_iff _ _ _ _).mp (h M hm
    (A.subgroupOf M) (B.subgroupOf M) (C.subgroupOf M) (D.subgroupOf M))
  rw [sub_score] at hh
  linarith only [bad,hp,hh,wt_le (show C ⊓ D ⊓ M ≤ C ⊓ D from inf_le_left)]

theorem reduce (h : Smaller G) (bad : 0 < score A B C D) : Minimal A B C D := by
  have aux (H : Subgroup G) (s : H = A ∨ H = B ∨ H = C ∨ H = D) : Clear H := by
    let N := H ⊓ center G
    haveI : N.Normal := ⟨fun x hx y => by
      rw [mem_center_iff.mp hx.2 y, mul_inv_cancel_right]; exact hx⟩
    intro a ha hc
    by_contra hn
    haveI : Nontrivial N := ⟨⟨a,ha,hc⟩,1,fun e => hn (congrArg Subtype.val e)⟩
    have hs : Nat.card (G ⧸ N) < Nat.card G := by
      rw [card_eq_card_quotient_mul_card_subgroup N]
      exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
    haveI := quoLow N
    have e : N ≤ A ∨ N ≤ B ∨ N ≤ C ∨ N ≤ D := by
      have t : N ≤ H := inf_le_left
      grind
    have Hs := bad.trans_le (saturate e)
    rw [← qscore (le_sup_right : N ≤ A ⊔ N) le_sup_right le_sup_right le_sup_right] at Hs
    exact not_lt_of_ge ((ing_iff _ _ _ _).mp (h _ hs _ _ _ _)) Hs
  exact ⟨mkTight h bad,aux A (by simp),aux B (by simp),aux C (by simp),aux D (by simp)⟩

end ClassThree

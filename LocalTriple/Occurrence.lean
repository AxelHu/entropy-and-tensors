import LocalTriple.Slices

/-! # An intrinsic obstruction to occurring as the third entry -/
namespace LocalTriple
open Subgroup ClassThree
universe u

/-- Some subgroup has a factorization with sufficient width on both sides. -/
def Wide (K : Type u) [Group K] : Prop :=
  ∃ J Y Z : Subgroup K, Y ≤ J ∧ Z ≤ J ∧
    Nat.card J * Nat.card (Y ⊓ Z : Subgroup K) = Nat.card Y * Nat.card Z ∧
    (Y.relIndex J + 1) * (Z.relIndex J + 1) < 2 * Y.relIndex J * Z.relIndex J

/-- The two exceptional patterns in the subgroup lattice. -/
def Blocked (K : Type u) [Group K] : Prop :=
  Nat.card K = 6 ∨ ∀ Y Z : Subgroup K, Y ≤ Z ∨ Z ≤ Y ∨ Y.index = 2 ∧ Z.index = 2

/-- Occurs, up to isomorphism, as the third entry of an Ingleton offender. -/
def Possible (K : Type u) [Group K] : Prop :=
  ∃ (G : Type u) (_ : Group G) (_ : Finite G) (A B C D : Subgroup G),
    Nonempty (K ≃* C) ∧ ¬ Ing A B C D

variable {G : Type*} [Group G] [Finite G] (A B C D : Subgroup G)

private lemma choices (h : ¬ Ing A B C D) (hc : Nat.card C = 6) :
    (A.relIndex C = 2 ∨ Nat.card (A ⊓ C : Subgroup G) = 2) ∧ A.relIndex C ≤ 3 := by
  have eq := footprint C A
  rw [foot_index,inf_comm C,hc] at eq
  have ne₁ : A.relIndex C ≠ 1 := by
    intro he
    rw [he,one_mul,←hc] at eq
    have full := eq_of_le_of_card_ge (show A ⊓ C ≤ C from inf_le_right) eq.ge
    exact h (swap _ _ _ _ (cmp _ _ _ _ (by rw [full];exact inf_le_right)))
  have ne₂ : Nat.card (A ⊓ C : Subgroup G) ≠ 1 := by
    intro he
    have bot := eq_of_le_of_card_ge (show (⊥ : Subgroup G) ≤ A ⊓ C from bot_le)
      (by rw [he];simp)
    exact h (cmp _ _ _ _ (by rw [←bot];exact bot_le))
  have div : A.relIndex C ∣ 6 := ⟨_,eq.symm⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 6) div
  generalize A.relIndex C = n at *
  rcases n with _|_|_|_|_|_|_|n <;> simp_all <;> omega

theorem exclude_six (hc : Nat.card C = 6) : Ing A B C D := by
  by_contra h
  obtain ⟨a,r⟩ := choices A B C D h hc
  obtain ⟨b,s⟩ := choices B A C D (mt (swap _ _ _ _) h) hc
  rcases a with a|a
  · exact h (sliced _ _ _ _ a (.inr ⟨hc.le,s⟩))
  rcases b with b|b
  · exact h (swap _ _ _ _ (sliced _ _ _ _ b (.inr ⟨hc.le,r⟩)))
  exact h (exclude_two _ _ _ _ a b)

omit [Finite G] in
lemma sub_le {X Y : Subgroup G} (h : X.subgroupOf C ≤ Y.subgroupOf C) : X ⊓ C ≤ Y ⊓ C :=
  fun x hx => ⟨h (show (⟨x,hx.2⟩ : C) ∈ X.subgroupOf C from hx.1),hx.2⟩

theorem exclude_blocked (hc : Blocked C) : Ing A B C D := by
  rcases hc with h|h
  · exact exclude_six A B C D h
  rcases h (A.subgroupOf C) (B.subgroupOf C) with a|b|⟨a,b⟩
  · exact cmp _ _ _ _ (sub_le C a)
  · exact swap _ _ _ _ (cmp _ _ _ _ (sub_le C b))
  exact sliced _ _ _ _ a (.inl b)

lemma transfer_block {K H : Type*} [Group K] [Group H] (e : K ≃* H) (h : Blocked K) :
    Blocked H := by
  rcases h with h|h
  · exact .inl ((Nat.card_congr e.toEquiv).symm.trans h)
  right
  intro Y Z
  have t := h (Y.map (e.symm : H →* K)) (Z.map (e.symm : H →* K))
  rwa [Subgroup.map_le_map_iff_of_injective e.symm.injective,
    Subgroup.map_le_map_iff_of_injective e.symm.injective,index_map_equiv,
    index_map_equiv] at t

theorem not_blocked_of_possible {K : Type*} [Group K] (h : Possible K) : ¬ Blocked K := by
  obtain ⟨G,_,_,A,B,C,D,⟨e⟩,h⟩ := h
  exact fun b => h (exclude_blocked A B C D (transfer_block e b))

end LocalTriple

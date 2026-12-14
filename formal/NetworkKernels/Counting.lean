import NetworkKernels.Peel

/-! # Counting under the normal-subgroup-preserving split -/

namespace NetworkKernels
open Subgroup
variable {G H : Type*} [Group G] [Group H]

lemma card_ker_range (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]

lemma card_within (N B : Subgroup G) :
    Nat.card (N.subgroupOf B) = Nat.card (N ⊓ B : Subgroup G) := by
  rw [← subgroupOf_map_subtype, card_map_of_injective B.subtype_injective]

lemma Peel.normal_dvd {f : G →* G} (hf : Peel f) (N : Subgroup G) (hn : N.Normal) :
    Nat.card N ∣ Nat.card (N.subgroupOf f.range) * Nat.card (N.subgroupOf f.ker) := by
  let u := f.comp N.subtype
  have hr : u.range ≤ N ⊓ f.range := by
    rintro y ⟨x,rfl⟩
    exact ⟨hf.1 N hn x.val x.property,⟨x.val,rfl⟩⟩
  have hk : u.ker = f.ker.subgroupOf N := rfl
  rw [card_ker_range u, hk, card_within, card_within, card_within, inf_comm f.ker]
  exact Nat.mul_dvd_mul (card_dvd_of_le hr) dvd_rfl

lemma Peel.smaller [Finite G] {f : G →* G} (hf : Peel f) :
    Nat.card f.range < Nat.card G ∧ Nat.card f.ker < Nat.card G := by
  obtain ⟨x,hx⟩ := hf.2.1
  obtain ⟨y,hy,hy'⟩ := hf.2.2
  haveI : Nontrivial f.range := ⟨⟨f x,x,rfl⟩,1,fun h => hx (congrArg Subtype.val h)⟩
  haveI : Nontrivial f.ker := ⟨⟨y,hy'⟩,1,fun h => hy (congrArg Subtype.val h)⟩
  rw [card_ker_range f]
  exact ⟨lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card,
    lt_mul_of_one_lt_left Nat.card_pos Finite.one_lt_card⟩

def lift (B : Subgroup G) (A : Subgroup B) : Subgroup G := A.map B.subtype

lemma card_lift (B : Subgroup G) (A : Subgroup B) :
    Nat.card (lift B A) = Nat.card A :=
  card_map_of_injective B.subtype_injective

lemma card_restrict (N B : Subgroup G) (A : Subgroup B) :
    Nat.card (N.subgroupOf (lift B A)) =
    Nat.card ((N.subgroupOf B).subgroupOf A) := by
  rw [card_within, card_within, ← card_lift B]
  suffices h : N ⊓ lift B A = lift B (N.subgroupOf B ⊓ A) by rw [h]
  ext x
  constructor
  · rintro ⟨hx,⟨y,hy,rfl⟩⟩
    exact ⟨y,⟨hx,hy⟩,rfl⟩
  · rintro ⟨y,⟨hx,hy⟩,rfl⟩
    exact ⟨hx,y,hy,rfl⟩

lemma Elementary.lift {p : ℕ} (B : Subgroup G) (A : Subgroup B)
    (ha : Elementary p A) : Elementary p (NetworkKernels.lift B A) := by
  constructor
  · rintro ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩
    exact Subtype.ext (congrArg (fun t : A => (t.val : G)) (ha.1 ⟨x,hx⟩ ⟨y,hy⟩))
  · rintro ⟨_,x,hx,rfl⟩
    exact Subtype.ext (congrArg (fun t : A => (t.val : G)) (ha.2 ⟨x,hx⟩))

end NetworkKernels

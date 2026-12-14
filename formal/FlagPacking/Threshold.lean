import FlagPacking.Cover

/-! The sharp threshold and the divisibilities at equality. -/
namespace FlagPacking
open NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}
variable [Nonempty I] [Nonempty J] [Nonempty K]

def width (b c : ℕ) := b-1+c
def minimum (b c : ℕ) := ((b-1)+(c-1)).choose (c-1)

lemma minimum_symm (b c : ℕ) : minimum b c = minimum c b := by
  unfold minimum
  rw [Nat.add_comm (c-1)]
  exact (Nat.choose_symm (show c-1 ≤ b-1+(c-1) by omega)).symm.trans
    (by rw [Nat.add_sub_cancel])

lemma size_minimum (b c : ℕ) (hc : 0 < c) :
    minimum b c * width b c = c * ((b-1)+c).choose c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  unfold minimum width
  rw [Nat.succ_sub_one, Nat.add_succ, mul_comm, Nat.add_one_mul_choose_eq, mul_comm]

omit [Group G] [DecidableEq G] [Nonempty I] [Nonempty K] in
lemma Packed.size (ht : Packed G I J K) :
    card G = card I * width (card J) (card K) := by
  have hj := Fintype.card_pos (α := J)
  have e := Nat.sub_add_cancel hj
  unfold Packed at ht
  unfold width
  rw [mul_add]
  linarith only [ht,congrArg (fun t => card I * t) e]

theorem threshold (H : UniqueTriple x y z) (ht : Packed G I J K) :
    minimum (card J) (card K) ≤ card I := by
  have h := bound H ht
  rw [ht.size,← size_minimum _ _ Fintype.card_pos] at h
  exact Nat.le_of_mul_le_mul_right h (by
    unfold width
    have := Fintype.card_pos (α := K)
    omega)

structure Sharp (G I J K : Type*) [Fintype G] [Fintype I] [Fintype J] [Fintype K]
    : Prop where
  toPacked : Packed G I J K
  eq : card I = minimum (card J) (card K)

omit [Group G] [DecidableEq G] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma Sharp.flip (ht : Sharp G I J K) : Sharp G I K J :=
  ⟨ht.toPacked.flip,ht.eq.trans (minimum_symm _ _)⟩

omit [Group G] [DecidableEq G] [Nonempty I] in
lemma Sharp.size (ht : Sharp G I J K) :
    card G = card K * ((card J-1)+card K).choose (card K) := by
  rw [ht.toPacked.size,ht.eq,size_minimum _ _ Fintype.card_pos]

lemma stabilizer_size (H : UniqueTriple x y z) (ht : Sharp G I J K) :
    count (card I) (p x z) 0 = card K := ((system H ht.toPacked).rigid ht.size).1

/-- Equality for the number of distinct translates, allowing repeats. -/
structure MinimalOrbit (J : Type*) [Fintype J] (x : I → G) (z : K → G) : Prop where
  packed : Packed G I J K
  eq : card G = count (card I) (p x z) 0 * ((card J-1)+card K).choose (card K)

theorem orbit_bound (H : UniqueTriple x y z) (ht : Packed G I J K) :
    count (card I) (p x z) 0 * ((card J-1)+card K).choose (card K) ≤ card G :=
  (system H ht).orbit

lemma minimal (H : UniqueTriple x y z) (ht : Sharp G I J K) :
    MinimalOrbit J x z := by
  exact ⟨ht.toPacked,by rw [stabilizer_size H ht,ht.size]⟩

lemma integral (H : UniqueTriple x y z) (ht : MinimalOrbit J x z) :
    (∀ g, card I ∣ p x z g) ∧ (∀ h, card I ∣ q x y z h) := by
  obtain ⟨hp,hq⟩ := (system H ht.packed).orbit_rigid ht.eq
  constructor
  · intro g
    apply hp
    have t := ceiling H g
    have u : p x z g ≤ card I * card K :=
      (card_le_card sdiff_subset).trans (le_of_eq (size_bag H g))
    have v := ht.packed
    unfold Packed at v
    rcases le_total (card J) (card K) with h | h
    · rw [min_eq_left h]
      omega
    rw [min_eq_right h]
    exact u
  intro h
  apply hq
  rcases le_total (card J) (card K) with l | l
  · rw [min_eq_left l]
    exact (card_le_card inter_subset_left).trans (le_of_eq (size_bag (flip H) h))
  rw [min_eq_right l]
  exact (card_le_card inter_subset_right).trans (le_of_eq (size_bag H 1))

end FlagPacking

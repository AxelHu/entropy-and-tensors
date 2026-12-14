import DigitTPP.Action
import Mathlib.Data.Finite.Sum

/-! The dihedral bound for any abelian subgroup with an outside inverter. -/
namespace DigitTPP
variable {G I J K : Type*} [Group G] [Finite G] [Finite I] [Finite J] [Finite K]
    {x : I → G} {y : J → G} {z : K → G} {A : Subgroup G} {t : G}

theorem inversion (h : UniqueTriple x y z) [IsMulCommutative A]
    (out : t ∉ A) (inv : Inverts A t) :
    3 * (Nat.card I * Nat.card J * Nat.card K) ≤ A.index ^ 2 * Nat.card G := by
  obtain ⟨p⟩ := prism inv
  let f := Sum.elim (p.slot x y z)
    (Sum.elim (shift ∘ p.slot y z x) (shift ∘ shift ∘ p.slot z x y))
  have inj : Function.Injective f := by
    rintro (i|j|k) (i'|j'|k') e
    · exact congrArg _ (p.slot_inj h e)
    · exact (p.separate out inv h i j' e).elim
    · exact (p.separate out inv (circle (circle h)) k' i (congrArg shift e.symm)).elim
    · exact (p.separate out inv h i' j e.symm).elim
    · exact congrArg _ (congrArg _ (p.slot_inj (circle h) (shift_inj e)))
    · exact (p.separate out inv (circle h) j k' (shift_inj e)).elim
    · exact (p.separate out inv (circle (circle h)) k i' (congrArg shift e)).elim
    · exact (p.separate out inv (circle h) j' k (shift_inj e.symm)).elim
    · exact congrArg _ (congrArg _ (p.slot_inj (circle (circle h)) (shift_inj (shift_inj e))))
  have u := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sum,Nat.card_sum] at u
  simp only [Nat.card_prod,← A.index_eq_card,A.index_mul_card] at u
  convert u using 1 <;> ring

theorem four_thirds (h : UniqueTriple x y z) [IsMulCommutative A]
    (out : t ∉ A) (inv : Inverts A t) (idx : A.index = 2) :
    3 * (Nat.card I * Nat.card J * Nat.card K) ≤ 4 * Nat.card G := by
  simpa [idx] using inversion h out inv

end DigitTPP

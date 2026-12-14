import PowerCover.Split
import DigitTPP.Sets

/-! The subset triple product property, written with indexing types. -/
namespace PowerCover
open QuadraticTPP
variable {G H : Type*} [Group G] [Group H]
variable {I J K : Type*}

/-- Indexed subsets. Injectivity of each map is automatic when all types are inhabited. -/
abbrev UniqueTriple (x : I → G) (y : J → G) (z : K → G) := DigitTPP.UniqueTriple x y z

lemma of_subgroups {X Y Z : Subgroup G} (h : TPP X Y Z) :
    UniqueTriple X.subtype Y.subtype Z.subtype := by
  intro i i' j j' k k' e
  obtain ⟨a,b,c⟩ := h _ (X.mul_mem i.property (X.inv_mem i'.property))
    _ (Y.mul_mem j.property (Y.inv_mem j'.property))
    _ (Z.mul_mem k.property (Z.inv_mem k'.property)) e
  exact ⟨Subtype.ext (mul_inv_eq_one.mp a), Subtype.ext (mul_inv_eq_one.mp b),
    Subtype.ext (mul_inv_eq_one.mp c)⟩

theorem lift_sets (π : G →* H) (onto : Function.Surjective π)
    {x : I → H} {y : J → H} {z : K → H} (h : UniqueTriple x y z) :
    ∃ (a : I × π.ker → G) (b : J → G) (c : K → G), UniqueTriple a b c := by
  choose s hs using onto
  refine ⟨fun i => s (x i.1) * i.2.val, s ∘ y, s ∘ z, ?_⟩
  rintro ⟨i,u⟩ ⟨i',v⟩ j j' k k' e
  have e' := congrArg π e
  simp only [map_mul, map_inv, Function.comp_apply, hs,
    show π u.val = 1 from u.property, show π v.val = 1 from v.property,
    mul_one, map_one] at e'
  obtain ⟨rfl,rfl,rfl⟩ := h i i' j j' k k' e'
  simp only [mul_inv_cancel,mul_one,mul_inv_eq_one] at e
  exact ⟨Prod.ext rfl (Subtype.ext (mul_left_cancel e)), rfl, rfl⟩

theorem lift_ratio (π : G →* H) (onto : Function.Surjective π) :
    Nat.card (I × π.ker) * Nat.card J * Nat.card K * Nat.card H =
      Nat.card I * Nat.card J * Nat.card K * Nat.card G := by
  rw [Nat.card_prod,ClassThree.split π,MonoidHom.range_eq_top.mpr onto,
    Subgroup.card_top]
  ac_rfl

end PowerCover

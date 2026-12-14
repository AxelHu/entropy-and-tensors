import ClassThree.Bound

/-! # Ingleton for all finite groups of class at most three -/
namespace ClassThree
open Subgroup
universe u

theorem by_order (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G] [Low G],
    Nat.card G = n → Holds G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G gr fin lowG e A B C D
    have hs : Smaller G := fun X _ _ _ h => ih _ (h.trans_eq e) X rfl
    by_contra hy
    have bad := lt_of_not_ge (mt (ing_iff A B C D).mpr hy)
    exact hy (reduce hs bad).ingleton

/-- No conditions on the characteristic, the order of the group, or the four subgroups. -/
theorem ingleton {G : Type u} [Group G] [Finite G] (h : upperCentralSeries G 3 = ⊤)
    (A B C D : Subgroup G) :
  Nat.card (A ⊓ B : Subgroup G) * Nat.card (A ⊓ C : Subgroup G) *
    Nat.card (A ⊓ D : Subgroup G) * Nat.card (B ⊓ C : Subgroup G) *
    Nat.card (B ⊓ D : Subgroup G) ≤
  Nat.card A * Nat.card B * Nat.card (C ⊓ D : Subgroup G) *
    Nat.card (A ⊓ B ⊓ C : Subgroup G) * Nat.card (A ⊓ B ⊓ D : Subgroup G) := by
  haveI := low_iff.mpr h
  exact by_order (Nat.card G) G rfl A B C D

end ClassThree

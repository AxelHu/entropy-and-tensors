import LocalTriple.Perm
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic

/-! # Two disjoint translation orbits -/
namespace LocalTriple.Model
open Equiv
noncomputable section
variable (n : ℕ)
abbrev Ω := ZMod 2 ⊕ ZMod n
abbrev S := Perm (Ω n)
def a : Ω n := Sum.inl 0
def b : Ω n := Sum.inl 1
def c : Ω n := Sum.inr 0
def A : Subgroup (S n) := inside {a n,b n,c n}
def B : Subgroup (S n) := inside ({a n}ᶜ : Set (Ω n))
def D : Subgroup (S n) := preserve {a n,c n}

def shifts : Multiplicative (ZMod 2 × ZMod n) →* S n where
  toFun x := sumCongr (Equiv.addLeft x.toAdd.1) (Equiv.addLeft x.toAdd.2)
  map_one' := by
    ext y
    cases y <;> simp
  map_mul' := by
    intro x y
    ext z
    cases z <;> simp [add_assoc]

def C : Subgroup (S n) := (shifts n).range

lemma shift_left (u : ZMod 2) (v : ZMod n) (w : ZMod 2) :
    shifts n (.ofAdd (u,v)) (Sum.inl w) = Sum.inl (u+w) := rfl

lemma shift_right (u : ZMod 2) (v : ZMod n) (w : ZMod n) :
    shifts n (.ofAdd (u,v)) (Sum.inr w) = Sum.inr (v+w) := rfl

lemma shift_inj : Function.Injective (shifts n) := by
  intro u v e
  have e₁ : Sum.inl (u.toAdd.1+0) = (Sum.inl (v.toAdd.1+0) : Ω n) :=
    congrArg (fun f => f (a n)) e
  have e₂ : Sum.inr (u.toAdd.2+0) = (Sum.inr (v.toAdd.2+0) : Ω n) :=
    congrArg (fun f => f (c n)) e
  exact Multiplicative.toAdd.injective
    (Prod.ext (by simpa using e₁) (by simpa using e₂))

variable [NeZero n]
lemma zcard : Nat.card (ZMod n) = n := by rw [Nat.card_eq_fintype_card,ZMod.card]

lemma cyclic (odd : Odd n) : IsCyclic (C n) := by
  haveI : IsAddCyclic (ZMod 2 × ZMod n) :=
    AddGroup.isAddCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,by
      rw [zcard,zcard,Nat.coprime_two_left]; exact odd⟩
  exact isCyclic_of_surjective (shifts n).rangeRestrict (shifts n).rangeRestrict_surjective

lemma size_C : Nat.card (C n) = 2 * n := by
  calc
    _ = Nat.card (Multiplicative (ZMod 2 × ZMod n)) :=
      Nat.card_range_of_injective (shift_inj n)
    _ = Nat.card (ZMod 2 × ZMod n) := Nat.card_congr Multiplicative.toAdd
    _ = _ := by rw [Nat.card_prod,zcard,zcard]

end
end LocalTriple.Model

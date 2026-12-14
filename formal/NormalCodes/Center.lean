import NormalCodes.Code

/-! # A central layer of a subdirect code -/
namespace NormalCodes
open Subgroup

variable {Q : Type*} [Group Q] {J : Type*} {B : J → Type*} [∀ j, Group (B j)]

structure Subdirect (f : ∀ j, Q →* B j) : Prop where
  onto : ∀ j, Function.Surjective (f j)
  separate : ∀ x y, (∀ j, f j x = f j y) → x = y

variable {f : ∀ j, Q →* B j} (hf : Subdirect f)

namespace Subdirect

include hf in
theorem central (x : Q) : x ∈ center Q ↔ ∀ j, f j x ∈ center (B j) := by
  constructor
  · intro hx j
    refine mem_center_iff.mpr fun y => ?_
    obtain ⟨t,rfl⟩ := hf.onto j y
    rw [← map_mul, ← map_mul, mem_center_iff.mp hx t]
  · intro hx
    refine mem_center_iff.mpr fun y => hf.separate _ _ fun j => ?_
    rw [map_mul, map_mul, mem_center_iff.mp (hx j)]

def onCenter : center Q →* (∀ j, center (B j)) where
  toFun x j := ⟨f j x,(hf.central x).mp x.property j⟩
  map_one' := funext fun j => Subtype.ext (map_one (f j))
  map_mul' _ _ := funext fun j => Subtype.ext (map_mul (f j) _ _)

theorem center_injective : Function.Injective hf.onCenter := by
  intro x y h
  exact Subtype.ext (hf.separate x y fun j => congrArg Subtype.val (congrFun h j))

def next (j : J) : Q ⧸ center Q →* B j ⧸ center (B j) :=
  QuotientGroup.map _ _ (f j) (fun x hx => (hf.central x).mp hx j)

theorem subdirect_next : Subdirect hf.next := by
  constructor
  · intro j y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨t,rfl⟩ := hf.onto j u
    exact ⟨↑t,rfl⟩
  · intro x y h
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective y
    refine QuotientGroup.eq.mpr ((hf.central _).mpr fun j => ?_)
    rw [map_mul, map_inv]
    exact QuotientGroup.eq.mp (h j)

end Subdirect

/-- For a nontrivial finite p-group, passing to the next central layer
preserves the prime and strictly decreases the order. -/
theorem central_descent {p : ℕ} [Fact p.Prime] [Nontrivial Q] [Finite Q]
    (hq : IsPGroup p Q) :
    IsPGroup p (Q ⧸ center Q) ∧ Nat.card (Q ⧸ center Q) < Nat.card Q :=
  ⟨hq.of_surjective _ (QuotientGroup.mk'_surjective _),
    quotient_card_lt ((nontrivial_iff_ne_bot _).mp hq.center_nontrivial)⟩

end NormalCodes

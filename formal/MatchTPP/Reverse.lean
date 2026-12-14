import MatchTPP.Coordinates
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent

/-! Realization inside a finite Heisenberg group over a general finite abelian target. -/
noncomputable section
namespace MatchTPP
open Axes DigitTPP
variable {W I κ : Type*} [AddCommGroup W] [Fintype κ] {e : ℕ} [NeZero e]

omit [NeZero e] in
lemma reduce (ann : ∀ x : W, e • x = 0) (n : ℕ) (x : W) : (n%e) • x = n • x := by
  have h := congrArg (fun m : ℕ => m • x) (Nat.mod_add_div n e)
  change (n%e + e * (n/e)) • x = _ at h
  rw [add_smul,Nat.mul_comm e,mul_smul,ann,smul_zero,add_zero] at h
  exact h

def pairing (κ : Type*) [Fintype κ] (ann : ∀ x : W, e • x = 0) :
    (κ → ZMod e) →+ (κ → W) →+ W where
  toFun x := dotN κ W (fun t => (x t).val)
  map_zero' := by ext; simp
  map_add' := fun _ _ => by ext; simp [ZMod.val_add,reduce ann,add_smul,Finset.sum_add_distrib]

lemma transport (ann : ∀ x : W, e • x = 0) (x : κ → ℕ) (y : κ → W) :
    pairing κ ann (fun t => (x t : ZMod e)) y = dotN κ W x y := by
  change dotN κ W _ _ = _
  simp only [eval,ZMod.val_natCast,reduce ann]

theorem reverse (ann : ∀ x : W, e • x = 0)
    {r : I → κ → ℕ} {c : I → κ → W} (h : Matching (dotN κ W) r c) :
    let B := pairing κ ann
    UniqueTriple (X B) (Y B) (Z B (fun i t => (r i t : ZMod e)) c) ∧
    Nat.card (E B) = e ^ Fintype.card κ * Nat.card W ^ Fintype.card κ * Nat.card W := by
  dsimp only
  constructor
  · apply (equivalence _ _ _).mpr
    intro i j
    rw [transport,transport]; exact h i j
  rw [size,Nat.card_fun,Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card (α:=κ)]

end MatchTPP

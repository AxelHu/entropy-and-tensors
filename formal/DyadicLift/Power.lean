import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-! Two-sided star ideal powers, without a commutative ring or field hypothesis. -/
namespace DyadicLift
variable {R : Type*} [Ring R] [StarRing R]

structure Seed (R : Type*) [Ring R] [StarRing R] where
  sub : AddSubgroup R
  left : ∀ r x, x ∈ sub → r*x ∈ sub
  right : ∀ r x, x ∈ sub → x*r ∈ sub
  adj : ∀ x, x ∈ sub → star x ∈ sub

namespace Seed
variable (K : Seed R)

inductive At : ℕ → R → Prop where
  | base (x) : At 0 x
  | step {n x y} : x ∈ K.sub → At n y → At (n+1) (x*y)
  | plus {n x y} : At n x → At n y → At n (x+y)

variable {K} {n m : ℕ} {x y : R}

lemma first (h : x ∈ K.sub) : K.At 1 x := by
  simpa only [mul_one] using At.step h (At.base 1)

lemma At.entry (h : K.At n x) (pos : 1 ≤ n) : x ∈ K.sub := by
  induction h with
  | base => omega
  | step a _ _ => exact K.right _ _ a
  | plus _ _ a b => exact K.sub.add_mem (a pos) (b pos)

lemma At.lmul (h : K.At n x) (r : R) : K.At n (r*x) := by
  induction h with
  | base => exact .base _
  | step a b _ => rw [← mul_assoc]; exact .step (K.left _ _ a) b
  | plus _ _ a b => rw [mul_add]; exact .plus a b

lemma At.mul (h : K.At n x) (e : K.At m y) : K.At (n+m) (x*y) := by
  induction h with
  | base => rw [zero_add]; exact e.lmul _
  | step a _ c => rw [Nat.succ_add,mul_assoc]; exact .step a c
  | plus _ _ a b => rw [add_mul]; exact .plus a b

lemma At.rmul (h : K.At n x) (r : R) : K.At n (x*r) :=
  h.mul (.base _)

lemma At.neg (h : K.At n x) : K.At n (-x) := by
  simpa only [neg_one_mul] using h.lmul (-1)

lemma At.sub (h : K.At n x) (e : K.At n y) : K.At n (x-y) :=
  sub_eq_add_neg x y ▸ h.plus e.neg

lemma At.starred (h : K.At n x) : K.At n (star x) := by
  induction h with
  | base => exact .base _
  | step a _ c => rw [star_mul]; exact c.mul (first (K.adj _ a))
  | plus _ _ a b => rw [star_add]; exact .plus a b

lemma At.shrink (h : K.At n x) (mn : m ≤ n) : K.At m x := by
  induction h generalizing m with
  | base =>
    obtain rfl : m=0 := by omega
    exact .base _
  | step a _ c =>
    cases m with
    | zero => exact .base _
    | succ i => exact .step a (c (by omega))
  | plus _ _ a b => exact .plus (a mn) (b mn)

lemma zeroAt (K : Seed R) (n : ℕ) : K.At n 0 := by
  induction n with
  | zero => exact .base _
  | succ n h => simpa only [zero_mul] using At.step K.sub.zero_mem h

def Ends (K : Seed R) (n : ℕ) := ∀ x, K.At n x → x=0

end Seed
end DyadicLift

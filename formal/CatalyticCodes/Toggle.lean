import CatalyticCodes.Quaternion
import Mathlib.Tactic.Ring
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
A degree-(4,4) zero witness for the binary pentagon. Three arguments:
compute the invariant's exponent under the displayed shuffle, translate
the twenty bits, and pair the terms by a sign-reversing bijection.
-/

namespace CatalyticCodes
namespace Toggle

abbrev Bits := Four (ZMod 2)
abbrev Array5 := Bits × Bits × Bits × Bits × Bits

def dot4 (a b : Bits) :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2.1*b.2.2.1 + a.2.2.2*b.2.2.2

def cycle (x : Array5) :=
  let (a,b,c,d,e) := x
  dot4 a b + dot4 b c + dot4 c d + dot4 d e + dot4 e a

def shuffle (x : Array5) : Array5 :=
  let (a,b,c,d,e) := x
  (a, (b.1,b.2.2.2,b.2.1,b.2.2.1),
      (c.2.1,c.1,c.2.2.2,c.2.2.1),
      (d.2.2.1,d.1,d.2.1,d.2.2.2),
      (e.2.2.1,e.2.2.2,e.1,e.2.1))

def exponent (x : Array5) := cycle x - cycle (shuffle x)

def shift : Array5 :=
  ((0,1,0,0),(0,1,1,0),(1,1,1,0),(1,1,0,0),(0,1,0,0))

set_option maxHeartbeats 500000 in
theorem change_sign (x : Array5) : exponent (x + shift) = exponent x + 1 := by
  simp only [exponent,cycle,shuffle,dot4,shift,Prod.fst_add,Prod.snd_add]
  ring_nf
  all_goals simp [show (2 : ZMod 2) = 0 from rfl]
  decide

def sign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

theorem flips (z : ZMod 2) : sign (z+1) = -sign z := by
  revert z; decide

theorem zero_sum : ∑ x : Array5, sign (exponent x) = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight shift) (fun x => sign (exponent x))
  change (∑ x : Array5, sign (exponent (x + shift))) = _ at h
  simp_rw [change_sign,flips,Finset.sum_neg_distrib] at h
  omega

end Toggle
end CatalyticCodes

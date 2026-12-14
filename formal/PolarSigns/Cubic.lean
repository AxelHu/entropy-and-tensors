import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Logic.Function.Iterate

/-!
A trace-one idempotent lifts if and only if its residue has
*some* trace-one lift. No division, commutativity or characteristic
assumptions. The same cubic step applies at every iteration.
-/
namespace PolarSigns

variable {R S : Type*} [Ring R] [Ring S]

def defect (a : R) := a * a - a
def cubic (a : R) := 3 * a^2 - 2 * a^3

theorem cubic_defect (a : R) :
    defect (cubic a) = defect a ^ 2 * (4 * defect a - 3) := by
  simp only [defect,cubic,show (2:R) = 1+1 by norm_num,
    show (3:R)=1+1+1 by norm_num,show (4:R)=1+1+1+1 by norm_num,
    pow_succ,pow_zero,one_mul,mul_sub,sub_mul,mul_add,add_mul,mul_one,mul_assoc]
  noncomm_ring

theorem nil_step (a : R) (n : ℕ) (h : defect a ^ (2 * n) = 0) :
    defect (cubic a) ^ n = 0 := by
  have hc : Commute (defect a) (4 * defect a - 3) :=
    ((Commute.ofNat_right _ _).mul_right (Commute.refl _)).sub_right (Commute.ofNat_right _ _)
  rw [cubic_defect,(hc.pow_left 2).mul_pow,← pow_mul,h,zero_mul]

theorem nil_iterate (n : ℕ) (a : R) (h : defect a ^ (2^n) = 0) :
    defect (cubic^[n] a) = 0 := by
  induction n generalizing a with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rw [pow_succ'] at h
    exact ih _ (nil_step _ _ h)

theorem residue_fixed (π : R →+* S) (a : R) (h : π a * π a = π a) (n : ℕ) :
    π (cubic^[n] a) = π a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [cubic,map_sub,map_mul,map_ofNat,ih,pow_succ,pow_zero,one_mul,h]
    noncomm_ring

variable [StarRing R]

def Balanced (a : R) : Prop := a + star a = 1
def Polar (e : R) : Prop := Balanced e ∧ e * e = e

theorem star_eq {a : R} (h : Balanced a) : star a = 1 - a :=
  eq_sub_of_add_eq (by rw [add_comm]; exact h)

theorem cubic_balance {a : R} (h : Balanced a) : Balanced (cubic a) := by
  unfold Balanced cubic
  rw [star_sub,star_mul,star_mul,star_pow,star_pow,star_eq h,star_ofNat,star_ofNat]
  noncomm_ring

theorem balance_iterate (n : ℕ) {a : R} (h : Balanced a) :
    Balanced (cubic^[n] a) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact cubic_balance ih

theorem polish (a : R) (h : Balanced a) (hn : IsNilpotent (defect a)) :
    ∃ n : ℕ, Polar (cubic^[n] a) := by
  obtain ⟨n,hn⟩ := hn
  have hk : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
  have hz : defect a ^ (2^n) = 0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hk
    rw [hk,pow_add,hn,zero_mul]
  exact ⟨n,balance_iterate n h,sub_eq_zero.mp (nil_iterate _ _ hz)⟩

theorem lift_coset (π : R →+* S)
    (nil : ∀ d : R, π d = 0 → IsNilpotent d) (b : S) :
    (∃ e : R, Polar e ∧ π e = b) ↔
      b * b = b ∧ ∃ a : R, Balanced a ∧ π a = b := by
  constructor
  · rintro ⟨e,⟨h,h'⟩,rfl⟩
    exact ⟨by rw [← map_mul,h'],e,h,rfl⟩
  · rintro ⟨hb,a,h,rfl⟩
    obtain ⟨n,hn⟩ := polish a h (nil _ (by rw [defect,map_sub,map_mul,hb,sub_self]))
    exact ⟨_,hn,residue_fixed π a hb n⟩

end PolarSigns

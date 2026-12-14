import PriceDigits.Binomial
import Mathlib.Tactic.LinearCombination

/-! Powers of an order-p slot have an exact top-period relation up to a unit. -/
noncomputable section
namespace PriceDigits
open Multiplicative

variable {W R : Type*} [AddCommGroup W] [CommRing R] {p : ℕ} [Fact p.Prime]

theorem period (δ : Multiplicative W →* R) (x : W) (hx : p • x = 0)
    (nil : IsNilpotent (p:R)) :
    ∃ u : R, IsUnit u ∧ inc δ x ^ p = p * inc δ x * u := by
  obtain ⟨z,eq⟩ := carry_eq p δ x
  rw [hx,show inc δ 0 = 0 by simp [inc]] at eq
  have ey : inc δ x ^ p = p * inc δ x * (-(1+inc δ x*z)) := by
    linear_combination -eq
  have nx : IsNilpotent (inc δ x * z) := by
    obtain ⟨k,hk⟩ := nil
    refine ⟨p*k,?_⟩
    rw [mul_pow,pow_mul,ey,mul_pow,mul_pow,hk,zero_mul,zero_mul,zero_mul]
  exact ⟨_,nx.isUnit_one_add.neg,ey⟩

theorem raise_slot (δ : Multiplicative W →* R) (x : W) (hx : p • x = 0)
    (b : ℕ) (nil : (p:R)^(b+1) = 0) (a : R)
    (nz : (p:R)^b * inc δ x * a ≠ 0) :
    inc δ x ^ (1 + b*(p-1)) * a ≠ 0 := by
  obtain ⟨u,unit,eq⟩ := period δ x hx ⟨_,nil⟩
  have step (k : ℕ) : inc δ x ^ (1 + k*(p-1)) = (p:R)^k * inc δ x * u^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← add_assoc,pow_add,ih,pow_succ,pow_succ]
      have hh : inc δ x * inc δ x ^ (p-1) = p * inc δ x * u := by
        rw [← pow_succ',Nat.sub_add_cancel (Fact.out : p.Prime).pos,eq]
      linear_combination (p:R)^k * u^k * hh
  rw [step]
  intro e
  apply nz
  apply (unit.pow b).mul_right_cancel
  rw [zero_mul,mul_right_comm]
  exact e

end PriceDigits

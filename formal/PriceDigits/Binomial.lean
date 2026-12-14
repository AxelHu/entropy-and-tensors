import PriceDigits.Exchange
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Nilpotent.Basic

/-! Integral carrying and the extra p-adic layers of a top slot. -/
noncomputable section
namespace PriceDigits
open Multiplicative

variable {W R : Type*} [AddCommGroup W] [CommRing R] {p : ℕ} [Fact p.Prime]

theorem binomial (p : ℕ) [Fact p.Prime] (x : R) :
    ∃ z : R, (x+1)^p - 1 = x^p + p*x*(1+x*z) := by
  have ep := (Fact.out : p.Prime)
  have e : ∑ k ∈ Finset.range p, x^k * (p.choose k : R) =
      (∑ k ∈ Finset.range (p-2), x^(k+2) * (p.choose (k+2) : R)) + x*p + 1 := by
    let f := fun k : ℕ => x^k * (p.choose k : R)
    have e := Finset.sum_range_succ' f (p-1)
    rw [Nat.sub_add_cancel ep.pos] at e
    have h := Finset.sum_range_succ' (fun k => f (k+1)) (p-2)
    rw [show p-2+1 = p-1 by have := ep.two_le; omega] at h
    rw [show ∑ k ∈ Finset.range p, x^k * (p.choose k : R) = ∑ k ∈ Finset.range p, f k from rfl,
      e,h]
    simp [f]
  have dv : (p:R)*x^2 ∣ ∑ k ∈ Finset.range (p-2), x^(k+2) * (p.choose (k+2) : R) := by
    apply Finset.dvd_sum
    intro k hk
    have lt := Finset.mem_range.mp hk
    obtain ⟨v,eq⟩ := ep.dvd_choose_self (show k+2 ≠ 0 by omega) (by omega)
    refine ⟨x^k * v,?_⟩
    rw [eq,Nat.cast_mul,pow_add]
    ring
  obtain ⟨z,hz⟩ := dv
  refine ⟨z,?_⟩
  rw [add_pow,Finset.sum_range_succ]
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one,e,hz]
  ring

theorem carry_eq (p : ℕ) [Fact p.Prime] (δ : Multiplicative W →* R) (x : W) :
    ∃ z : R, inc δ (p • x) = inc δ x ^ p + p * inc δ x * (1 + inc δ x * z) := by
  obtain ⟨z,eq⟩ := binomial p (inc δ x)
  refine ⟨z,?_⟩
  rw [← eq,inc,inc,sub_add_cancel,ofAdd_nsmul,map_pow]

theorem replace_eq (p : ℕ) [Fact p.Prime] (δ : Multiplicative W →* R)
    (x : W) (t : ℕ) :
    ∃ z : R, inc δ ((p^t) • x) = inc δ x ^ (p^t) + p * inc δ x * z := by
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    let y := inc δ x
    obtain ⟨v,hv⟩ := ih
    obtain ⟨z,hz⟩ := carry_eq p δ (p^t • x)
    have e : p * y ∣ inc δ (p^t • x) - y^(p^t) :=
      ⟨v,by rw [hv];unfold y;ring⟩
    have dm := dvd_trans e (sub_dvd_pow_sub_pow (inc δ (p^t • x)) (y^(p^t)) p)
    have ey : y ∣ inc δ (p^t • x) := by
      rw [hv]
      exact dvd_add (dvd_pow_self y (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have dm' := dvd_mul_of_dvd_left (mul_dvd_mul_left (p:R) ey) (1+inc δ (p^t • x)*z)
    obtain ⟨b,hb⟩ := dvd_add dm dm'
    refine ⟨b,?_⟩
    rw [pow_succ',mul_smul,hz,mul_comm p _,pow_mul]
    unfold y at hb
    rw [← hb]
    ring

end PriceDigits

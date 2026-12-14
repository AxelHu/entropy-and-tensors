import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.GroupWithZero.Associated

/-! A comparison of prime powers that needs no UFD. -/
namespace QuadraticTPP

variable {A : Type*} [CommMonoidWithZero A] [IsCancelMulZero A] {π : A}

lemma half (h : Prime π) {x y : A}
    (eq : ∀ n : ℕ, π^n ∣ x ↔ π^n ∣ y) (e : ℕ)
    (d : π^(2*e+1) ∣ x*y) : π^(e+1) ∣ x := by
  induction e with
  | zero =>
    have hp : π ∣ x*y := by simpa using d
    simpa using (h.dvd_mul.mp hp).elim id (by simpa using (eq 1).mpr)
  | succ e ih =>
    have hx := ih ((pow_dvd_pow π (by omega : 2*e+1 ≤ 2*(e+1)+1)).trans d)
    have hy := (eq _).mp hx
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    rw [ha, hb, mul_mul_mul_comm, show 2*(e+1)+1 = (e+1+(e+1))+1 by omega,
      pow_succ, pow_add π (e+1) (e+1), mul_dvd_mul_iff_left (mul_ne_zero (pow_ne_zero _ h.ne_zero) (pow_ne_zero _ h.ne_zero))] at d
    rcases h.dvd_mul.mp d with hpa | hpb
    · rw [ha, pow_succ]
      exact mul_dvd_mul_left _ hpa
    · rw [eq, hb, pow_succ]
      exact mul_dvd_mul_left _ hpb

lemma impossible (h : Prime π) (e : ℕ) : ¬ π^(e+1) ∣ π^e := by
  intro hh
  rw [← mul_one (π^e), pow_succ] at hh
  exact h.not_unit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left
    (pow_ne_zero e h.ne_zero)).mp hh))

end QuadraticTPP

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.Lattice.Fold
import ArithmeticCloud.Representations

/-! Uniform subpower price; explicit integer-power bounds in place of asymptotic notation. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Binary

theorem prime_factor_budget {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) (a : ℕ) :
    (a+1)^k ≤ (if p < 2^k then k^k else 1)*p^a := by
  split
  · have h : a+1 ≤ k*(2^(a/k)) := by
      have e := Nat.div_add_mod a k
      have t := Nat.mod_lt a hk
      have u := Nat.mul_le_mul_left k (show a/k+1 ≤ 2^(a/k) from Nat.lt_two_pow_self)
      rw [Nat.mul_add, Nat.mul_one] at u
      omega
    calc
      _ ≤ (k*(2^(a/k)))^k := Nat.pow_le_pow_left h k
      _ = k^k*2^(k*(a/k)) := by rw [mul_pow,← pow_mul,mul_comm (a/k)]
      _ ≤ _ := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_div_le a k)).trans
        (Nat.pow_le_pow_left hp.two_le a))
  · rename_i h
    rw [one_mul]
    calc
      _ ≤ (2^a)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
      _ = (2^k)^a := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) a

def overhead (k : ℕ) := (k^k)^(2^k)

theorem divisor_budget {k : ℕ} (hk : 0 < k) (M : ℕ) :
    M.divisors.card^k ≤ overhead k * M := by
  by_cases hM : M = 0
  · simp [hM,zero_pow hk.ne']
  have h : (∏ p ∈ M.primeFactors, p^M.factorization p) = M := by
    simpa only [Nat.prod_factorization_eq_prod_primeFactors] using
      (Nat.prod_factorization_pow_eq_self hM)
  rw [Nat.card_divisors hM, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ M.primeFactors, (if p < 2^k then k^k else 1)*p^M.factorization p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      exact fun p hp => prime_factor_budget (Nat.prime_of_mem_primeFactors hp) hk _
    _ ≤ _ := by
      rw [prod_mul_distrib,h, ← prod_filter (fun p => p < 2^k) (fun _ => k^k),prod_const]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (Nat.pow_pos hk)
      exact (card_le_card (t:= range (2^k))
        (fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (by simp)

def height (n : ℕ) :=
  (range (36*4^n+1)).sup (fun M => M.divisors.card)

def cost (n : ℕ) := 61 * (height n)^2

theorem height_le {n M : ℕ} (h : M ≤ 36*4^n) : M.divisors.card ≤ height n :=
  le_sup (f := fun M => M.divisors.card) (mem_range.mpr (Nat.lt_succ_of_le h))

theorem height_pos (n : ℕ) : 1 ≤ height n := by
  simpa using height_le (n:=n) (M:=1) (by have := Nat.one_le_pow n 4 (by decide); omega)

theorem cost_pos (n : ℕ) : 1 ≤ cost n := by
  have := Nat.one_le_pow 2 (height n) (height_pos n)
  unfold cost; omega

theorem cost_mono {n j : ℕ} (h : n ≤ j) : cost n ≤ cost j := by
  unfold cost height
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply sup_mono
  apply range_mono
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) _

theorem height_budget {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (height n)^k ≤ overhead k * (36*4^n) := by
  obtain ⟨M,hm,he⟩ := exists_mem_eq_sup (range (36*4^n+1))
    ⟨0,mem_range.mpr (by omega)⟩ (fun M => M.divisors.card)
  rw [show height n = _ from he]
  exact (divisor_budget hk M).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hm)))

theorem cost_budget {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (cost n)^k ≤ 61^k * (overhead k * 36)^2 * 16^n := by
  unfold cost
  rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_budget hk n) 2)).trans
  rw [← mul_assoc (overhead k),mul_pow,← pow_mul,mul_comm n 2,pow_mul]
  exact le_of_eq (by ring)

theorem bounded_fibre {M D n : ℕ} (hD : 1 < D) (leD : D ≤ 15)
    (leM : M ≤ 36*4^n) (P : Finset (ℤ × ℤ)) (hp : ∀ p ∈ P, form D p = M) :
    P.card ≤ cost n := by
  refine (card_form hD P hp).trans ?_
  have h := Nat.mul_le_mul (show 4*D ≤ 60 by omega)
    (Nat.pow_le_pow_left (height_le leM) 2)
  have h' := Nat.one_le_pow 2 (height n) (height_pos n)
  unfold cost
  omega

end Binary

end ArithmeticCloud

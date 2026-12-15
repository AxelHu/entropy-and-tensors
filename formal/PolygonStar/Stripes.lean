import PlanarStar.Budget
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Tactic.GCongr
/-! A no-borrow criterion: if a signed digit expansion is
small in every position then the mask tests all its signs at once. -/
open Finset
namespace PolygonStar
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 500000

-- Re-use the three-channel monomial expansion of PlanarStar,
-- with only channels 1 and 3 active. This permits a much larger
-- degree in the first variable. The coefficient bound is larger too.
def radix : ℕ := 2^512
def slots : ℕ := 1645*146
def mask : ℕ := (radix / 2) * ((radix^slots - 1)/(radix-1))

def geo : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + radix * geo n

def stripe (n : ℕ) := (radix / 2)*geo n

private theorem geo_eq (n : ℕ) : radix^n = 1+(radix-1)*geo n := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [pow_succ, ih, geo]
    have h : 1 ≤ radix := by decide
    have hn := Nat.add_sub_of_le h
    have he : radix = 1+(radix-1) := hn.symm
    calc
      _ = (1+(radix-1)*geo n)*(1+(radix-1)) := congrArg _ he
      _ = 1+(radix-1)*(1+(1+(radix-1))*geo n) := by ring
      _ = _ := by rw [hn]

lemma mask_all (l : ℕ) : (radix/2)*((radix^l-1)/(radix-1)) = stripe l := by
  have hg (n : ℕ) : (radix^n-1)/(radix-1) = geo n := by
    apply Nat.div_eq_of_eq_mul_right (by decide)
    rw [geo_eq]
    omega
  unfold stripe
  rw [hg]

lemma mask_eq : mask = stripe slots := mask_all slots

private lemma strip_one (n m : ℕ) (h : m &&& stripe (n+1) = 0) :
    m % radix < radix / 2 ∧ (m / radix) &&& stripe n = 0 := by
  have he : stripe (n+1) = radix / 2 + radix * stripe n := by
    unfold stripe
    rw [geo]
    ring
  constructor
  · have hb := congrArg (fun a : ℕ => a.testBit 511) h
    simp only [Nat.testBit_and, Nat.zero_testBit] at hb
    let z := stripe n
    rw [he] at hb
    change (m.testBit 511 && (radix/2 + radix*z).testBit 511) = false at hb
    simp only [Nat.testBit_eq_decide_div_mod_eq, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hb
    norm_num [radix] at hb ⊢
    omega
  · have hz : stripe (n+1) / radix = stripe n := by
      rw [he]
      norm_num [radix]
      omega
    rw [← hz]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    unfold radix
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_and, h, Nat.zero_testBit]

lemma sign_peel {a z w : ℤ} (ha : a.natAbs < radix / 2)
    (hw : w = a + (radix:ℤ)*z) (hn : 0 ≤ w) (hd : w.toNat % radix < radix / 2) :
    0 ≤ a ∧ 0 ≤ z ∧ z.toNat = w.toNat / radix := by
  norm_num [radix] at *
  omega

theorem signs (n : ℕ) (f : ℕ → ℤ) (w : ℤ)
    (hs : ∀ k < n, (f k).natAbs < radix / 2)
    (he : w = ∑ k ∈ range n, f k * (radix:ℤ)^k)
    (hw : 0 ≤ w) (hm : w.toNat &&& stripe n = 0) : ∀ k < n, 0 ≤ f k := by
  induction n generalizing f w with
  | zero => omega
  | succ n ih =>
    obtain ⟨hsmall,htail⟩ := strip_one n w.toNat hm
    let z := ∑ k ∈ range n, f (k+1) * (radix:ℤ)^k
    have h : w = f 0 + (radix:ℤ)*z := by
      rw [he, sum_range_succ']
      unfold z
      rw [mul_sum, add_comm]
      simp only [pow_zero,mul_one,pow_succ]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    obtain ⟨h0,hz,heq⟩ := sign_peel (hs _ (Nat.succ_pos n)) h hw hsmall
    rw [← heq] at htail
    intro k hk
    cases k with
    | zero => exact h0
    | succ k =>
      exact ih (fun l => f (l+1)) z (fun j hj => hs (j+1) (by omega)) rfl hz htail k (by omega)
end PolygonStar

import PrefixColours

/-!
A statement-only reader needs just Mathlib notation. The first two statements
index vertices from 0. The finite deletion estimate uses 1 through N.
-/

open Finset
namespace PrefixColourTests

theorem lower {α : Type*} [DecidableEq α] (C : ℕ → ℕ → α)
    (hr : ∀ i j k, i ≠ j → i ≠ k → C i j = C i k → j = k)
    (hc : ∀ i j k, i ≠ j → i ≠ k → C j i = C k i → j = k)
    (r : ℝ) (h : r < Real.sqrt 2) (N : ℕ) :
    ∃ n ≥ N, r*n < (((((range n) ×ˢ (range n)).filter (fun e => e.1 ≠ e.2)).image
      (fun e => C e.1 e.2)).card : ℝ) :=
  PrefixColours.lower C hr hc r h N

theorem upper :
    ∃ C : ℕ → ℕ → ℕ, (∀ i j, C i j = C j i) ∧ (∀ i j, C i (C i j) = j) ∧
      (∀ n i j, i < n → j < n → C i j < Nat.sqrt (2*n^2)) ∧
      (∀ n, ((((range n) ×ˢ (range n)).filter (fun e => e.1 ≠ e.2)).image
        (fun e => C e.1 e.2)).card ≤ Nat.sqrt (2*n^2)) :=
  PrefixColours.upper

theorem density {α : Type*} [DecidableEq α] (C : ℕ × ℕ → α)
    (S : Finset (ℕ × ℕ)) {N k : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (hl : r < Real.sqrt 2)
    (hk : r + 3 < (Real.sqrt 2 - r) * ((k:ℝ)/3)) (hN : 2^k ≤ N)
    (hp : ∀ e ∈ S, ∀ f ∈ S, C e = C f →
      (e.1 = f.1 → e = f) ∧ (e.2 = f.2 → e = f))
    (hc : ∀ n, N/2^k < n → n ≤ N →
      ((((((Ico 1 (n+1)) ×ˢ (Ico 1 (n+1))).filter (fun e => e.1 ≠ e.2)) ∩ S).image C).card
        : ℝ) ≤ r*n) :
    N^2 < (2^k)^2 *
      ((((Ico 1 (N+1)) ×ˢ (Ico 1 (N+1))).filter (fun e => e.1 ≠ e.2)) \ S).card :=
  PrefixColours.density hr hl hk hN hp hc

#print axioms lower
#print axioms upper
#print axioms density

end PrefixColourTests

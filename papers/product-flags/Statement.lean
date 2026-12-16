import ProductFlags

/-!
Only Mathlib objects appear in the four statements. At position n we
observe the product of the two prefixes of size n+1.
-/

open Module Finset Real
open scoped Pointwise
namespace ProductFlagTests

theorem sets {G : Type*} [Group G] [DecidableEq G]
    (A B : ℕ → Finset G) (ha : Monotone A) (hb : Monotone B)
    (aa : ∀ n, #(A n) = n) (bb : ∀ n, #(B n) = n) :
    let d := fun n : ℕ => #(A (n+1) * B (n+1))
    (∀ N, ∃ n ≥ N, 2*n ≤ d n) ∧
    ∀ N : ℕ, 1 ≤ N →
      ((Nat.log 2 N : ℝ) + 2 - (2:ℝ)^(Nat.log 2 N + 1) / N ≤
        ∑ n ∈ Ico 1 N, (d n : ℝ) / (n * ((n:ℝ)+1))) ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ 2 →
        (∑ n ∈ Ico 1 N, (max 0 (log r + log ((n+1:ℕ):ℝ) - log (d n)) -
          max 0 (log r + log n - log (d n)))) ≤
          (Nat.log 2 N : ℝ) * log r +
            max 0 (log r + log N - log (↑(2^(Nat.log 2 N + 1):ℕ):ℝ)) := by
  have h := ProductFlags.group_schedule A B ha hb aa bb
  exact ⟨h.late,fun _ hn => h.optimal hn⟩

theorem spaces {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    (A B : ℕ → Submodule K D) (ha : Monotone A) (hb : Monotone B)
    (aa : ∀ n, finrank K (A n) = n) (bb : ∀ n, finrank K (B n) = n) :
    let d := fun n : ℕ => finrank K ↥(A (n+1) * B (n+1))
    (∀ N, ∃ n ≥ N, 2*n ≤ d n) ∧
    ∀ N : ℕ, 1 ≤ N →
      ((Nat.log 2 N : ℝ) + 2 - (2:ℝ)^(Nat.log 2 N + 1) / N ≤
        ∑ n ∈ Ico 1 N, (d n : ℝ) / (n * ((n:ℝ)+1))) ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ 2 →
        (∑ n ∈ Ico 1 N, (max 0 (log r + log ((n+1:ℕ):ℝ) - log (d n)) -
          max 0 (log r + log n - log (d n)))) ≤
          (Nat.log 2 N : ℝ) * log r +
            max 0 (log r + log N - log (↑(2^(Nat.log 2 N + 1):ℕ):ℝ)) := by
  have h := ProductFlags.linear_schedule A B ha hb aa bb
  exact ⟨h.late,fun _ hn => h.optimal hn⟩

theorem set_flag [DecidableEq (Multiplicative (ℕ → ZMod 2))] :
    ∃ A : ℕ → Finset (Multiplicative (ℕ → ZMod 2)),
      Monotone A ∧ (∀ n, #(A n) = n) ∧
      ∀ n, 1 ≤ n → #(A (n+1) * A (n+1)) = 2^(Nat.log 2 n + 1) :=
  ProductFlags.group_example

theorem space_flag (p : ℕ) [Fact p.Prime] :
    ∃ A : ℕ → Submodule (ZMod p) (AlgebraicClosure (ZMod p)),
      Monotone A ∧ (∀ n, finrank (ZMod p) (A n) = n) ∧
      ∀ n, 1 ≤ n → finrank (ZMod p) ↥(A (n+1) * A (n+1)) = 2^(Nat.log 2 n + 1) :=
  ProductFlags.linear_example p

#print axioms sets
#print axioms spaces
#print axioms set_flag
#print axioms space_flag

end ProductFlagTests

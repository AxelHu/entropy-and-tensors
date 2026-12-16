import Mathlib.Analysis.MeanInequalities

/-! The obstruction: labelling an arbitrary finite source to hit every small test sparsely. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

/-- The finite counting identity behind sparse simultaneous labelling. -/
theorem occupancy {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V] (A : Finset V) :
    (∑ g : X → V, (2:ℕ)^#{x | g x ∈ A}) =
      (Fintype.card V + #A)^Fintype.card X := by
  classical
  let f (x : X) (v : V) := if v ∈ A then (2:ℕ) else 1
  have h (x : X) : ∑ v, f x v = Fintype.card V + #A := by
    calc
      _ = ∑ v : V, (1 + if v ∈ A then 1 else 0) := by
        apply sum_congr rfl
        intro v _
        simp only [f]
        split <;> simp
      _ = _ := by simp [sum_add_distrib]
  calc
    _ = ∑ g : X → V, ∏ x, f x (g x) := by
      refine sum_congr rfl ?_
      intro g _
      have hp := prod_filter (s := univ) (fun x => g x ∈ A) (fun _ => (2:ℕ))
      simpa only [prod_const] using hp
    _ = ∏ x, ∑ v, f x v := (Fintype.prod_sum f).symm
    _ = _ := by simp [h]

/-- Every test in F of size at most B receives fewer than k labels. -/
theorem sparse {X V : Type} [Fintype X] [Fintype V] [DecidableEq V]
    (k B : ℕ) (F : Finset (Finset V)) (hB : ∀ A ∈ F, #A ≤ B)
    (h : #F * (Fintype.card V + B)^Fintype.card X <
      2^k * (Fintype.card V)^Fintype.card X) :
    ∃ g : X → V, ∀ A ∈ F, #{x | g x ∈ A} < k := by
  classical
  by_contra! hn
  apply (not_le_of_gt h)
  calc
    _ = ∑ _ : X → V, (2:ℕ)^k := by simp [mul_comm]
    _ ≤ ∑ g : X → V, ∑ A ∈ F, (2:ℕ)^#{x | g x ∈ A} := by
      refine sum_le_sum fun g _ => ?_
      obtain ⟨A, hA, hbad⟩ := hn g
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hbad).trans
        (single_le_sum (f := fun A : Finset V => (2:ℕ)^#{x | g x ∈ A})
          (fun _ _ => Nat.zero_le _) hA)
    _ = ∑ A ∈ F, (Fintype.card V + #A)^Fintype.card X := by
      rw [sum_comm]
      exact sum_congr rfl fun A _ => occupancy (X:=X) A
    _ ≤ ∑ _ ∈ F, (Fintype.card V + B)^Fintype.card X := by
      exact sum_le_sum fun A hA => Nat.pow_le_pow_left (Nat.add_le_add_left (hB A hA) _) _
    _ = _ := by simp

end Pruning

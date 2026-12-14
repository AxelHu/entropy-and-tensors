import CommutingGraph.Search

/-! Power-law cutoffs and their final period bound. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

def bound (p C v : ℕ) := (C*p) ^ ((v+1) ^ Nat.log 2 p)

lemma bound_pos {p C : ℕ} (hp : 0 < p) (hc : 0 < C) (v : ℕ) : 0 < bound p C v :=
  Nat.pow_pos (Nat.mul_pos hc hp)

lemma bound_next {p C v n s r : ℕ} (hc : 0 < C) (hv : 0 < v)
    (hq : C*s ≤ (C*p)^((v+1)^n)) (hr : r ≤ s * (C * s^v)) :
    C*r ≤ (C*p)^((v+1)^(n+1)) := by
  rw [pow_succ (v+1),pow_mul]
  calc
    _ ≤ C * (s * (C * s^v)) := Nat.mul_le_mul_left _ hr
    _ = C^2 * s^(v+1) := by ring
    _ ≤ C^(v+1) * s^(v+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc (by omega))
    _ = (C*s)^(v+1) := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hq _

theorem adaptive_search {K : Subgroup H} (h : Two K) {p C v : ℕ} (hp : budget K ≤ p)
    (hc : 0 < C) (hv : 0 < v) :
    ∃ U ≤ K, ready K U (C * U.index^v) ∧ U.index ≤ bound p C v := by
  have hi : C*K.index ≤ (C*p)^((v+1)^0) := by
    simpa using Nat.mul_le_mul_left C ((budget_idx K).trans hp)
  obtain ⟨U,hu,hr,n,hn,hb⟩ := search h hp (fun s => C * s^v)
    (fun n s => C*s ≤ (C*p)^((v+1)^n)) (fun _ hs => Nat.mul_pos hc (Nat.pow_pos hs))
    hi (fun _ _ _ _ => bound_next hc hv)
  refine ⟨U,hu,hr,(Nat.le_mul_of_pos_left _ hc).trans (hb.trans ?_)⟩
  exact Nat.pow_le_pow_right (Nat.mul_pos hc ((budget_pos K).trans_le hp))
    (Nat.pow_le_pow_right (Nat.succ_pos _) hn)

end CommutingGraph

import CommutingGraph.Select
import Mathlib.Data.Nat.Log

/-! The cut search uses at most the binary logarithm of the initial price. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {K : Subgroup H} {p : ℕ}

def budget (K : Subgroup H) := K.index * Nat.card ↥⁅K,K⁆

lemma budget_pos (K : Subgroup H) : 0 < budget K :=
  Nat.mul_pos (idx_pos _) Nat.card_pos

lemma budget_idx (K : Subgroup H) : K.index ≤ budget K :=
  Nat.le_mul_of_pos_right _ Nat.card_pos

lemma budget_size (K : Subgroup H) : Nat.card ↥⁅K,K⁆ ≤ budget K :=
  Nat.le_mul_of_pos_left _ (idx_pos _)

theorem search (h : Two K) (hp : budget K ≤ p) (F : ℕ → ℕ) (P : ℕ → ℕ → Prop)
    (hF : ∀ s, 0 < s → 0 < F s) (hP : P 0 K.index)
    (hs : ∀ n s r, 0 < s → P n s → r ≤ s * F s → P (n+1) r) :
    ∃ U ≤ K, ready K U (F U.index) ∧ ∃ n ≤ Nat.log 2 p, P n U.index := by
  let active (n : ℕ) := ∃ U ≤ K, 2^n * price K U ≤ p ∧ P n U.index
  have hz : active 0 := ⟨K,le_rfl,by simpa using (price_init K).trans hp,hP⟩
  by_contra he
  have ha (n : ℕ) (hn : n ≤ (Nat.log 2 p).succ) : active n := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      obtain ⟨U,hu,hc,hq⟩ := ih (Nat.le_of_succ_le hn)
      rcases step h hu (hF _ (idx_pos U)) with hr|⟨W,hw,hi,hd⟩
      · exact absurd ⟨U,hu,hr,n,Nat.le_of_succ_le_succ hn,hq⟩ he
      refine ⟨W,hw.trans hu,?_,hs n _ _ (idx_pos U) hq hi⟩
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ hd).trans hc
  obtain ⟨U,_,hc,_⟩ := ha _ le_rfl
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).not_ge
    ((Nat.le_mul_of_pos_right _ (price_pos K U)).trans hc)

theorem fixed_search (h : Two K) (hp : budget K ≤ p) {M : ℕ} (hm : 0 < M) :
    ∃ U ≤ K, ready K U M ∧ U.index ≤ p * M ^ Nat.log 2 p := by
  have hs (n s r : ℕ) (_ : 0 < s) (hq : s ≤ p * M ^ n) (hr : r ≤ s * M) :
      r ≤ p * M ^ (n+1) := by
    rw [pow_succ,←mul_assoc]
    exact hr.trans (Nat.mul_le_mul_right _ hq)
  obtain ⟨U,hu,hr,n,hn,hb⟩ := search h hp (fun _ => M) (fun n s => s ≤ p * M^n)
    (fun _ _ => hm) (by simpa using (budget_idx K).trans hp) hs
  exact ⟨U,hu,hr,hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hn))⟩

end CommutingGraph

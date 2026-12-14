import BiasSpectrum.Derivatives
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The ordinal bookkeeping for atom refinements. Coefficients are
numbers of prime factors, with multiplicity. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped Ordinal

def primeLength (n : ℕ) := n.primeFactorsList.length

@[simp] lemma primeLength_one : primeLength 1 = 0 := by simp [primeLength]

lemma length_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    primeLength (m*n) = primeLength m + primeLength n := by
  unfold primeLength
  rw [(Nat.perm_primeFactorsList_mul hm.ne' hn.ne').length_eq,List.length_append]

lemma length_step {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    primeLength (p*m) = primeLength m + 1 := by
  rw [length_mul hp.pos hm,add_comm]
  simp [primeLength,Nat.primeFactorsList_prime hp]

def tally (c : ℕ → ℕ) : ℕ → Rank
  | 0 => 0
  | n+1 => ω^(n:Rank) * c (n+2) + tally c n

lemma tally_lt (c : ℕ → ℕ) (n : ℕ) : tally c n < ω^(n:Rank) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally]
    exact Ordinal.opow_mul_add_lt_opow (Ordinal.natCast_lt_omega0 _) ih
      (by exact_mod_cast Nat.lt_succ_self n)

lemma tally_head {c : ℕ → ℕ} {n d : ℕ} (h : c (n+2) < d) :
    tally c (n+1) < ω^(n:Rank)*d := by
  rw [tally]
  exact Ordinal.opow_mul_add_lt_opow_mul (tally_lt c n) (by exact_mod_cast h)

lemma tally_drop {f g : ℕ → ℕ} {s n : ℕ} (hs : 2 ≤ s) (hn : s ≤ n+1)
    (hd : f s < g s) (he : ∀ i, s < i → f i = g i) :
    tally f n < tally g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h|h
    · subst s
      exact (tally_head (n:=n) hd).trans_le (by rw [tally];exact le_self_add)
    · rw [tally,tally,he (n+2) h]
      exact add_lt_add_right (ih (by omega)) _

variable {ι : Type*} [Fintype ι]

def counts (size c : ι → ℕ) (d : ℕ) :=
  ∑ i, if size i = d then c i else 0

lemma counts_drop {size f g : ι → ℕ} {s : ι} {n : ℕ}
    (hs : 2 ≤ size s) (hn : size s ≤ n+1) (hd : f s < g s)
    (he : ∀ i, s ≠ i → size s ≤ size i → f i = g i) :
    tally (counts size f) n < tally (counts size g) n := by
  apply tally_drop hs hn
  · apply Finset.sum_lt_sum
    · intro i _
      by_cases h : size i = size s
      · rw [if_pos h,if_pos h]
        rcases eq_or_ne s i with rfl|h'
        · exact hd.le
        · exact (he _ h' h.ge).le
      · simp [h]
    · exact ⟨s,Finset.mem_univ _,by simpa only [if_true] using hd⟩
  intro t ht
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : size i = t
  · have hi : size s < size i := ht.trans_eq h.symm
    rw [he _ (fun e => hi.ne (congrArg size e)) hi.le]
  · simp [h]

#print axioms counts_drop

end
end BiasSpectrum

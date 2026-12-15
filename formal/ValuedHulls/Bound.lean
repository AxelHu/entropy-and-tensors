import ValuedHulls.Dominant

/-! A two-level bound: first the order in the perturbation, then the valuation
of its initial coefficient. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {B K Γ : Type*} [Fintype B] [DecidableEq B] [Field K]
  [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}

def Cap (ν : Valuation K Γ) (n : ℕ) (a : Γ) (P : K[X]) :=
  (∀ j < n, P.coeff j = 0) ∧ ν (P.coeff n) ≤ a

variable {P Q : K[X]} {a : Γ} {n : ℕ}

lemma Cap.times (hP : Cap ν n a P) (hQ : Cap ν n a Q) (k : ℕ) :
    Cap ν (n*(k+1)) (a^(k+1)) (P^k * Q) := by
  have e := ((show Begins P n (P.coeff n) from ⟨hP.1,rfl⟩).pow k).mul
    (show Begins Q n (Q.coeff n) from ⟨hQ.1,rfl⟩)
  rw [Nat.mul_succ]
  refine ⟨e.1,?_⟩
  rw [e.2,map_mul,map_pow,pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ zero_le' hP.2 _) hQ.2 zero_le' zero_le'

omit [DecidableEq B] in
lemma breaks (A : B → K[X]) (hp : 0 < a) (h : ¬ ∀ i, Cap ν n a (A i)) :
    ∃ m : ℕ, ∃ b : Γ, m ≤ n ∧ 0 < b ∧ (m = n → a < b) ∧
      (∀ i, Cap ν m b (A i)) ∧ ∃ i, ν ((A i).coeff m) = b := by
  have hx : ∃ j, j ≤ n ∧ ∃ i, (A i).coeff j ≠ 0 := by
    by_contra! hn
    apply h
    intro i
    refine ⟨fun j hj => hn j hj.le i,?_⟩
    rw [hn n le_rfl i,ν.map_zero]
    exact hp.le
  let m := Nat.find hx
  obtain ⟨hm,i,hi⟩ := Nat.find_spec hx
  obtain ⟨l,_,hl⟩ := exists_max_image univ (fun t => ν ((A t).coeff m)) ⟨i,mem_univ _⟩
  have hv (j) : Cap ν m (ν ((A l).coeff m)) (A j) := by
    refine ⟨?_,hl _ (mem_univ _)⟩
    intro k hk
    by_contra hn
    exact Nat.find_min hx hk ⟨hk.le.trans hm,_,hn⟩
  refine ⟨m,_,hm,(ν.pos_iff.mpr hi).trans_le (hl _ (mem_univ _)),?_,hv,l,rfl⟩
  intro e
  by_contra! he
  apply h
  intro j
  rw [← e]
  exact ⟨(hv j).1,(hv j).2.trans he⟩

end ValuedHulls

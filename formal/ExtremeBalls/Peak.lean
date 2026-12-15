import ExtremeBalls.Prize

/-! For every fixed positive deletion budget and sufficiently large dimension the maximizing block sizes fit in the stated Euclidean space. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

lemma peak_room {k r : ℕ} (hk : 0 < k) (hr : 4 ≤ r) (h : k*(k+1)<r) :
    2 ≤ peak r k ∧ k+1 ≤ r-peak r k := by
  constructor
  · rw [peak,Nat.le_div_iff_mul_le (Nat.succ_pos k)]
    nlinarith
  have hp : peak r k < r-k := by
    rw [peak,Nat.div_lt_iff_lt_mul (Nat.succ_pos k)]
    have h' : k ≤ r := by nlinarith
    zify [h']
    nlinarith
  omega

theorem peak_count {d k : ℕ} (hk : 0 < k) (hd : 3 ≤ d) (h : k*(k+1)<d+1) :
    ∃ n b, 2 ≤ n ∧ k+1 ≤ b ∧ d=n+b-1 ∧
      n+k+(n+k).choose k*b = peak (d+1) k + k + crown (d+1) k := by
  obtain ⟨hn,hb⟩ := peak_room hk (by omega) h
  have ht := peak_le (d+1) k
  refine ⟨_,_,hn,hb,by omega,?_⟩
  rw [crown,prize,mul_comm]

end ExtremeBalls

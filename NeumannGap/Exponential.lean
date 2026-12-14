import NeumannGap.Binomial

/-! The first two neighborhoods supply enough for the whole binomial sum. -/
namespace NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}

private lemma sum_weights (c n : ℕ) (r : ℝ) (hc : 2 ≤ c)
    (main : ∀ i : ℕ, 1 ≤ i → i ≤ c → weight c r i ≤ n)
    (extra : weight c r 2 + c < (n:ℝ)) :
    (1+r)^c < (n:ℝ) := by
  have hc' : 1 < c := hc
  have hp : 0 < (c:ℝ) := by exact_mod_cast show 0 < c by omega
  have e : (c:ℝ) * (1+r)^c =
      (∑ k ∈ range c, weight c r (k+1)) + c := by
    rw [add_comm (1:ℝ), add_pow, mul_sum]
    simp only [one_pow,mul_one]
    change (∑ k ∈ range (c+1), weight c r k) = _
    rw [sum_range_succ']
    simp [weight]
  have h : (∑ k ∈ range c, (weight c r (k+1) + if k = 1 then (c:ℝ) else 0)) <
      ∑ _k ∈ range c, (n:ℝ) := by
    apply sum_lt_sum
    · intro k hk
      by_cases h1 : k = 1
      · subst k; simpa using extra.le
      · simpa [h1] using main (k+1) (by omega) (mem_range.mp hk)
    · exact ⟨1,mem_range.mpr hc',by simpa using extra⟩
  rw [sum_add_distrib] at h
  simp only [sum_ite_eq', mem_range, if_pos hc', sum_const, card_range, nsmul_eq_mul] at h
  apply lt_of_mul_lt_mul_left _ hp.le
  rwa [e]

variable [Nonempty I] [Nonempty J] [Nonempty K]
theorem exponential (H : UniqueTriple x y z) (ho : card K ≤ card J) (hc : 2 ≤ card K)
    (close : card G < card I * card J + card I * card K)
    (r : ℝ) (hr : 1 ≤ r) (hrb : card K*r^2 = (card J:ℝ)) :
    (1+r)^(card K) < (card G:ℝ) := by
  have s := levels (fun i => (M x z i).card) (fun i => (N x y z i).card)
    _ _ r ho hc hr hrb (first H) (forward H) (backward H close)
  refine sum_weights _ _ _ hc ?_ (second_payment _ _ _ _ ho hc hrb (cubic H close))
  intro i hi hic
  rcases s i hi hic with h|h
  · exact h.trans (by exact_mod_cast card_le_univ _)
  · have hw : 0 ≤ weight (card K) r i := by
      have h0 : 0 ≤ r := by linarith
      unfold weight
      positivity
    exact (le_mul_of_one_le_left hw hr).trans (h.trans (by exact_mod_cast card_le_univ _))

end NeumannGap

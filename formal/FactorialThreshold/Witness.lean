import FactorialThreshold.OneBlock

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

/-- Finite budget for B block projections of size u. -/
def budget (r u g h n B : ℕ) :=
  let a := h*(r-u).choose (h+1)
  (2*u+4)*n*a + B*(r*(r*((h+1)*u).choose (h+1)) + ((4*g+4)*r)*a)

lemma budget_step {u g n B b P P' : ℕ}
    (hx : P' + h*b*(r-u).choose (h+1) ≤ P + r*((h+1)*u).choose (h+1)) :
    ((b+4*g+4)*r)*(h*(r-u).choose (h+1)) + (r*P' + budget r u g h n B)
      ≤ r*P + budget r u g h n (B+1) := by
  unfold budget
  nlinarith only [Nat.mul_le_mul_left r hx]

/-- Small subfamilies witnessing the leading sharp logarithmic bound.
The exponent has no implicit constants. The ambient dimension may be
replaced by any upper bound n, using at most B block projections. -/
theorem few_witnesses [Finite K] {u g n B : ℕ} (hr : uniform s r) (hn : s.Nonempty)
    (hh : 0 < h) (hu : u ≤ r) (hp : 0 < r) (hg : 0 < g)
    (hd : finrank K V ≤ n) (hB : finrank K V ≤ B*u) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ 1+B*(2+u/g) ∧
      s.card^(h*(r-u).choose (h+1)) ≤
      Nat.card K ^ (r*pressure t r (h+1) + budget r u g h n B) := by
  induction B generalizing V with
  | zero =>
    obtain ⟨A,hA⟩ := hn
    have := hr A hA
    have := cod_add A
    rw [zero_mul] at hB
    omega
  | succ B ih =>
    rcases one_block hr hn hh hu hp hg with h0|⟨S,J,b,hS,hJ,hJn,hN,hl⟩
    · obtain ⟨A,hA⟩ := hn
      refine ⟨{A},singleton_subset_iff.mpr hA,singleton_nonempty _,by simp,?_⟩
      apply (Nat.pow_le_pow_left h0 _).trans
      rw [←pow_mul]
      apply Nat.pow_le_pow_right Nat.card_pos
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2*u+4) hd)).trans
      dsimp only [budget]
      omega
    have hs := cod_add S
    rw [Nat.succ_mul] at hB
    obtain ⟨z,hz,hzn,hzc,hzN⟩ := ih hJ hJn (by omega) (by omega)
    obtain ⟨t,ht,htn,htc,hx⟩ := hl z hz hzn
    refine ⟨t,ht,htn,by rw [Nat.succ_mul];omega,?_⟩
    apply (Nat.pow_le_pow_left hN _).trans
    rw [mul_pow,←pow_mul]
    apply (Nat.mul_le_mul_left _ hzN).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right Nat.card_pos (budget_step hx)


end FactorialThreshold
end

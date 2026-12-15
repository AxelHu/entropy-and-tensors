import BilinearMoments.Surcharge

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


namespace Lines
variable {A : Lines ι l} {Ω : Type} [Fintype ι] [Fintype Ω] [Nonempty Ω]

lemma half_tail (hb : m+b ≤ d) : b * surcharge m d ≤ 1 := by
  rw [surcharge,if_neg (by omega),one_div,inv_pow,←div_eq_mul_inv]
  have h₀ : (b:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast Nat.lt_two_pow_self.le
  apply (div_le_one (by positivity)).mpr
  exact h₀.trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- The integer margin between the first and second lines can be
small only a bounded number of times. -/
theorem total_charge (R : ∀ v, A.Race v) (S : Finset ℕ) (e : N ∈ S)
    {Q : ℝ} (hQ : 2 ≤ Q) (hc : (Fintype.card ι:ℝ) ≤ Q^m)
    (f : ℕ → Ω → ℕ)
    (hp : ∀ j ∈ S, ∑ i, Q^(f j i) ≤ (Fintype.card Ω:ℝ) * ∑ i, term Q j A i)
    (ht : ∀ i, b ≤ (∑ j ∈ S, f j i) + b*f N i)
    (he : (R N).level = 0) (hg : m+b ≤ (R N).gap) :
    b ≤ (∑ j ∈ S, (R j).level) + penalty l m + 1 := by
  have hh (j : ℕ) (hj : j ∈ S) := expected_level (R j) hQ hc (f j) (hp j hj)
  have h₀ := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib] at h₀
  have h₁ := hh N e
  rw [he,Nat.cast_zero,zero_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) b)
  have h₃ := mul_le_mul_of_nonneg_left (half_tail hg) (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
  have h₄ := mul_le_mul_of_nonneg_left (total_surcharge R S m)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
  have h₅ : (Fintype.card Ω:ℝ)*b ≤
      (∑ j ∈ S, ∑ i, (f j i:ℝ)) + b * (∑ i, (f N i:ℝ)) := by
    rw [sum_comm, mul_sum,← sum_add_distrib]
    calc
      _ = ∑ _i : Ω, (b:ℝ) := by rw [sum_const,card_univ,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun i _ => by exact_mod_cast ht i)
  have ha : 0 < (Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  have hl : (b:ℝ) ≤ ↑((∑ j ∈ S, (R j).level) + penalty l m + 1) := by
    apply le_of_mul_le_mul_left _ ha
    push_cast
    linarith only [h₀,h₂,h₃,h₄,h₅]
  exact_mod_cast hl
end Lines


end BilinearMoments
end

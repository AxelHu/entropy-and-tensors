import NullWindow.Ratio

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {q m t c : ℕ}

lemma factor_step (q a : ℕ) :
    factor q (a+1) = (q:ℝ)*factor q a + (q-1) := by
  unfold factor
  rw [pow_succ]
  ring

lemma outer_step (hq : 1 < q) (j d : ℕ) :
    (q:ℝ)^2 * (factor q d / factor q (j+1)) ≤ factor q (d+1) / factor q j := by
  rw [←mul_div_assoc,div_le_div_iff₀ (factor_pos hq _) (factor_pos hq _)]
  have h : (1:ℝ) < q := by exact_mod_cast hq
  have h' (x) : (q:ℝ) * factor q x ≤ factor q (x+1) := by
    rw [factor_step]; linarith
  nlinarith only [mul_le_mul (h' d) (h' j)
    (mul_nonneg (zero_le_one.trans h.le) (factor_pos hq j).le) (factor_pos hq _).le]

lemma inner_step (hq : 1 < q) (r a : ℕ) :
    factor q (r+a+1) / factor q (a+1) ≤ factor q (r+a) / factor q a := by
  rw [div_le_div_iff₀ (factor_pos hq _) (factor_pos hq _),factor_step,factor_step q a]
  have h : (1:ℝ) < q := by exact_mod_cast hq
  have h' : factor q a ≤ factor q (r+a) := by
    exact sub_le_sub (pow_le_pow_right₀ h.le (show a+1 ≤ r+a+1 by omega)) le_rfl
  nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h')]

lemma growth_drop (hq : 1 < q) (m h t r a d : ℕ) :
    (q:ℝ)^(2+m*(r+a).choose h) * growth q m (h+1) t r (a+1) d ≤
      growth q m (h+1) t r a (d+1) := by
  have h0 : (0:ℝ) < q := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hq
  have h1 := outer_step hq (r+a) d
  have h2 := pow_le_pow_left₀ (div_pos (factor_pos hq _) (factor_pos hq _)).le (inner_step hq r a) t
  have h3 := mul_le_mul h1 h2 (pow_pos (div_pos (factor_pos hq _) (factor_pos hq _)) _).le
    (div_pos (factor_pos hq _) (factor_pos hq _)).le
  have h4 := div_le_div_of_nonneg_right h3 (pow_pos h0 (m*(r+a).choose (h+1))).le
  refine le_trans (le_of_eq ?_) h4
  rw [growth,←add_assoc r a 1,Nat.choose_succ_succ,mul_add,pow_add,pow_add]
  field_simp

/-- Exact, nonasymptotic strong log-concavity of the single-cluster terms.
The two finite Gaussian correction factors both help rather than hurt. -/
theorem phase_gap (hq : 1 < q) (ha : a+2 ≤ c) (m h t r : ℕ) :
    (q:ℝ)^(2+m*(r+a).choose h) *
        phaseMass q m (h+2) t r c (a+2) * phaseMass q m (h+2) t r c a ≤
      phaseMass q m (h+2) t r c (a+1)^2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  have he := growth_drop hq m h t r a d
  have h1 := mul_le_mul_of_nonneg_left he (mass_pos hq m (h+2) t r (a+2+d) a).le
  have h2 := mul_le_mul_of_nonneg_left h1 (mass_pos hq m (h+2) t r (a+2+d) (a+1)).le
  rw [←mass_step hq m (h+1) t r a (c := a+2+d) (d := d+1) (by omega)] at h2
  rw [mass_step hq m (h+1) t r (a+1) (d := d) rfl,pow_two]
  exact (le_of_eq (by ac_rfl)).trans h2


end NullWindow
end

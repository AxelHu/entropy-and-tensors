import ExteriorEntropy.Amount

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable [FiniteDimensional K V] [Finite K] {L : ℝ}

lemma linear_bound (hs : uniform s r) (hne : s.Nonempty) (hr : k+2 ≤ r) :
    (k+1:ℝ)*amount s r 1 ≤ (r+2*(k+1:ℝ))*((pressure s r (k+2):ℝ)/r.choose (k+2)) := by
  have hr0 : 0 < r := by omega
  have h := factorial_family hs hr0 (by omega : 0 < k+1) hne
  have hN := card_pos.mpr hne
  have hw := hr0.trans_le (width_at_least hs hne)
  have hq := two_field K
  have hh := lg_mono hq (by positivity) h
  rw [lg_pow,lg_mul _ hr0 hN,lg_mul _ (pow_pos hw _) (pow_pos Nat.card_pos _),
    lg_pow,lg_base hq] at hh
  push_cast at hh
  have hC : (0:ℝ) < r.choose (k+2) := by exact_mod_cast Nat.choose_pos hr
  unfold amount surcharge
  rw [←mul_div_assoc,le_div_iff₀ hC]
  linarith only [hh]

lemma combined_linear (hs : uniform s r) (hne : s.Nonempty) (hr : k+2 ≤ r)
    (hL : 0 ≤ L) (hL' : L ≤ 1) :
    (k+2-L)*amount s r L ≤ (r+2*(k+1:ℝ))*raw s r (k+2) L := by
  have h0 : 0 < r := by omega
  have h1 := linear_bound hs hne hr
  have h2 := amount_upper hs hne h0 hL
  have h3 := surcharge_cost hs hne h0
  have h4 : (2:ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
  have h5 := mul_le_mul_of_nonneg_left h4 (surcharge_pos hs hne h0)
  have h6 : surcharge s r ≤ (width s:ℝ)-r := by linarith only [h3,h5]
  have h7 : amount s r L + (k+1:ℝ)*surcharge s r ≤
      (r+2*(k+1:ℝ))*((width s:ℝ)-r) := by
    have h8 := Nat.cast_nonneg (α := ℝ) k
    linarith only [h2,mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (k+1:ℝ)),
      mul_nonneg h8 ((surcharge_pos hs hne h0).trans h6)]
  rw [raw_eq hs hr]
  have h9 : amount s r L = amount s r 1 + (1-L)*surcharge s r := by unfold amount;ring
  linarith only [h1,mul_le_mul_of_nonneg_left h7 (sub_nonneg.mpr hL'),
    congrArg (fun x => (k+1:ℝ)*x) h9]

lemma surcharge_paid (hs : uniform s r) (hne : s.Nonempty) (hr : k+2 ≤ r)
    (hL' : L ≤ 1) :
    (1-L)*surcharge s r*r ≤ 2*raw s r (k+2) L := by
  rw [raw_eq hs hr]
  have hh : 0 ≤ (pressure s r (k+2):ℝ)/r.choose (k+2) := by positivity
  linarith only [hh,mul_le_mul_of_nonneg_left
    (surcharge_cost hs hne (by omega)) (sub_nonneg.mpr hL')]

end ExteriorEntropy
end

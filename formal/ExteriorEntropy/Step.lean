import ExteriorEntropy.Score

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {D i j : ℕ} {x y L : ℝ}

lemma link_density (hD : 2 ≤ D) (hr : 2 ≤ r) (n : ℕ) :
    keep D * density r n ≤ density (r-1) (n-n/D) := by
  unfold density
  rw [←mul_div_assoc]
  apply (div_le_div_of_nonneg_right (budget_split hD n).1 (by positivity : 0 ≤ (r:ℝ)^2)).trans
  exact div_le_div_of_nonneg_left (by positivity) (by
    have : 0 < r-1 := by omega
    positivity) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le r 1) _)

lemma link_score (hD : 2 ≤ D) (hr : 2 ≤ r) (k n : ℕ) :
    keep D^((k+1)^2+(k+1))*curve (k+1) ((r:ℝ)-1) 0 (density r n) ≤
      score (k+1) D (r-1) (n-n/D) 0 := by
  have hk := keep_range hD
  have h1 := link_density hD hr n
  have h2 := curve_scale (k := k) (L := 0) (by positivity)
    (b := ((r-1:ℕ):ℝ)) (by positivity) (density_pos r n) hk.1 hk.2
  have h3 := h2.trans (curve_mono (by positivity) (by positivity)
    (mul_nonneg hk.1 (density_pos ..)) h1)
  rw [pow_add,mul_assoc]
  unfold score
  rw [←show ((r-1:ℕ):ℝ) = (r:ℝ)-1 by rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]]
  exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hk.1 _)

lemma time_step (hD : 2 ≤ D) (hr : D ≤ r) (hi : n ≤ i+(r+1)) :
    (r:ℝ)*keep D*(density r n - density r i) ≤ 1 := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hh : (n:ℝ) ≤ i + ((r:ℝ)+1) := by exact_mod_cast hi
  unfold density
  rw [←sub_div,←mul_div_assoc,div_le_one (by positivity : 0 < (r:ℝ)^2)]
  have h1 := mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)-i ≤ r+1) (keep_range hD).1
  linarith only [mul_le_mul_of_nonneg_left (h1.trans (keep_pay hD hr)) hp.le]

lemma time_scaled (hD : 2 ≤ D) (hr : D ≤ r) (hi : n ≤ i+(r+1)) (hin : i ≤ n)
    (k : ℕ) :
    (r:ℝ)*keep D^((k+2)^2)*(density r n - density r i) ≤
      keep D^((k+1)^2+(k+1)) := by
  have hk := keep_range hD
  have h1 := pow_le_pow_of_le_one hk.1 hk.2 (by
    nlinarith [Nat.zero_le k] : (k+1)^2+(k+1)+1 ≤ (k+2)^2)
  have h2 : 0 ≤ density r n - density r i := sub_nonneg.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast hin : (i:ℝ) ≤ n) (by positivity))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
    (Nat.cast_nonneg (α := ℝ) r)) h2).trans
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (time_step hD hr hi)
    (pow_nonneg hk.1 ((k+1)^2+(k+1)))]

end ExteriorEntropy
end

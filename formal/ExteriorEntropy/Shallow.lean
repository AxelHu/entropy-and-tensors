import ExteriorEntropy.Score

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable {D : ℕ} {L : ℝ}

lemma shallow_density (hD : 2 ≤ D) (hr : 0 < r) (hi : n/D < 2*D*r^2) :
    density r n ≤ 2*(D:ℝ)^2 := by
  have h1 := Nat.lt_div_mul_add (a := n) (by omega : 0 < D)
  have h2 : n ≤ 2*D^2*r^2 := by
    nlinarith only [h1,Nat.mul_le_mul_right D (show n/D+1 ≤ 2*D*r^2 from hi)]
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  unfold density
  rw [div_le_iff₀ (by positivity : 0 < (r:ℝ)^2)]
  exact_mod_cast h2

lemma shallow (hD : 2 ≤ D) (hr : start (k+2) D ≤ r)
    (hL : 0 ≤ L) (hL' : L ≤ 1) (hi : n/D < 2*D*r^2) :
    r * score (k+2) D r n L ≤ ((k+2:ℝ)-L)*((n/D:ℕ)+1:ℝ) := by
  have hp : 0 < r := lt_of_lt_of_le (by omega) ((start_degree _ _).trans hr)
  have hr' : (0:ℝ) < r := by exact_mod_cast hp
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hk := keep_range hD
  let x := density r n
  have hx : 0 ≤ x := density_pos ..
  have hh : x ≤ 2*(D:ℝ)^2 := shallow_density hD hp hi
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 1+x)
    (by linarith : 1+x ≤ 1+2*(D:ℝ)^2) (k+1)
  have h2 : 2*(D:ℝ)*(1+2*(D:ℝ)^2)^(k+1) ≤ r := by
    exact_mod_cast (start_large k D).trans hr
  have hb := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(D:ℝ))).trans h2
  have h3 := diff_power (k+1) (show (0:ℝ) ≤ 1 by norm_num) (show 1 ≤ 1+x by linarith)
  rw [one_pow,add_sub_cancel_left,Nat.cast_succ] at h3
  have hc : score (k+2) D r n L ≤ (k+2:ℝ)*(1+x)^(k+1)*x := by
    have hz := curve_pos (k := k+2) (L := L) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
      (Nat.cast_nonneg (α := ℝ) r) hx
    apply (mul_le_of_le_one_left hz (pow_le_one₀ hk.1 hk.2 (n := (k+2)^2))).trans
    apply (min_le_left ..).trans
    linarith only [h3,mul_nonneg hL hx]
  have he : (r:ℝ)^2 * x = n := mul_div_cancel₀ _ (by positivity)
  have h4 : (k+2:ℝ) ≤ 2*((k+2:ℝ)-L) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h5 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (r:ℝ)*x)
  have h6 : 2*(D:ℝ)*(1+x)^(k+1)*r*x ≤ (D:ℝ)*((n/D:ℕ)+1:ℝ) := by
    linarith only [h5,he,(budget_split hD n).2]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < D)
  have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ (k+2:ℝ)-L)
  linarith only [h7,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (D:ℝ)*r),
    mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (D:ℝ)*r*(1+x)^(k+1)*x)]

end ExteriorEntropy
end

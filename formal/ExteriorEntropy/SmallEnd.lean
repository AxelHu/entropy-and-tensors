import ExteriorEntropy.Target

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {D : ℕ} {y L P : ℝ}

lemma small_target (hD : 2 ≤ D) (hL' : L ≤ 1) (hy : 0 ≤ y) (hp : 0 ≤ P)
    (hr : 0 < r) (hr' : 2*D*(k+1) ≤ r)
    (hs : narrow k D*(y/r^2) ≤ 1)
    (ht : (k+2-L)*y ≤ (r+2*(k+1:ℝ))*P) :
    target (k+2) D r L y ≤ P := by
  have hk := keep_range hD
  have hD' : (0:ℝ) < D := by positivity
  have hr0 : (0:ℝ) < r := by positivity
  have hd' : 2*(D:ℝ)*(k+1) ≤ r := by exact_mod_cast hr'
  have h1 : keep D*((r:ℝ)+2*(k+1:ℝ)) ≤ r := by
    rw [keep,div_mul_eq_mul_div,div_le_iff₀ hD']
    linarith only [hd',Nat.cast_nonneg (α := ℝ) k]
  have h2 : keep D*((k+2-L)*y) ≤ (r:ℝ)*P := (mul_le_mul_of_nonneg_left ht hk.1).trans
    (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right h1 hp)
  have h3 := small_curve hD hL' (by positivity) hs r
  have h4 := curve_pos (k := k+2) (L := L) (by push_cast;linarith [Nat.cast_nonneg (α := ℝ) k])
    hr0.le (by positivity : 0 ≤ y/(r:ℝ)^2)
  have h5 := pow_le_pow_of_le_one hk.1 hk.2
    (show 2 ≤ (k+2)^2+(k+2) by omega)
  unfold target
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hr0.le) h4).trans
  have he : (r:ℝ)^2 * (y/r^2) = y := mul_div_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ hr0
  linarith only [h2,mul_le_mul_of_nonneg_left h3
    (mul_nonneg (sq_nonneg (r:ℝ)) hk.1),congrArg (fun z => keep D*(k+2-L)*z) he]

lemma target_score (hD : 2 ≤ D) (hL' : L ≤ 1) (hy : 0 ≤ y)
    (k r : ℕ) (hn : keep D*y ≤ (n:ℝ)) :
    target (k+1) D r L y ≤ r*score (k+1) D r n L := by
  have hk := keep_range hD
  have hh : L ≤ (k+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 := curve_scale hh (Nat.cast_nonneg (α := ℝ) r)
    (by positivity : 0 ≤ y/(r:ℝ)^2) hk.1 hk.2
  have h2 : keep D*(y/(r:ℝ)^2) ≤ density r n := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hn (by positivity)
  have h3 := h1.trans (curve_mono hh (by positivity) (mul_nonneg hk.1 (by positivity)) h2)
  unfold target score
  rw [pow_add,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
    (pow_nonneg hk.1 _)) (by positivity)

end ExteriorEntropy
end

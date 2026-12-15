import ExteriorEntropy.LinearBound

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {D : ℕ} {x y L P : ℝ}

def target (k D r : ℕ) (L y : ℝ) : ℝ :=
  (r:ℝ) * keep D^(k^2+k) * curve k r L (y/r^2)

def narrow (k D : ℕ) := 2*D*(k+1)*2^k

lemma narrow_pos (hD : 2 ≤ D) (k : ℕ) : 1 ≤ narrow k D := by
  unfold narrow
  exact Nat.succ_le_of_lt (by positivity)

lemma small_growth (hD : 2 ≤ D) (hx : 0 ≤ x)
    (ht : narrow k D*x ≤ 1) :
    2*(D:ℝ)*((1+x)^(k+1)-1) ≤ 1 := by
  have h0 : (1:ℝ) ≤ narrow k D := by exact_mod_cast narrow_pos hD k
  have h1 : 1+x ≤ 2 := by linarith only [ht,mul_le_mul_of_nonneg_right h0 hx]
  have h2 := diff_power k (show (0:ℝ) ≤ 1 by norm_num) (show 1 ≤ 1+x by linarith)
  rw [one_pow,add_sub_cancel_left] at h2
  have h3 := pow_le_pow_left₀ (show 0 ≤ 1+x by positivity) h1 k
  unfold narrow at ht
  push_cast at ht
  linarith only [ht,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*(D:ℝ) by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*(D:ℝ)*(k+1:ℝ)*x by positivity)]

lemma small_curve (hD : 2 ≤ D) (hL' : L ≤ 1) (hx : 0 ≤ x)
    (ht : narrow k D*x ≤ 1) (r : ℕ) :
    keep D * curve (k+2) r L x ≤ (k+2-L)*x := by
  have h1 := small_growth hD hx ht
  have h2 := diff_power (k+1) (show (0:ℝ) ≤ 1 by norm_num) (show 1 ≤ 1+x by linarith)
  rw [one_pow,add_sub_cancel_left,Nat.cast_succ] at h2
  have hD' : (0:ℝ) < D := by positivity
  have h3 : keep D*((k+2:ℝ)*(1+x)^(k+1)-L) ≤ k+2-L := by
    rw [keep,div_mul_eq_mul_div,div_le_iff₀ hD']
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k+2:ℝ) by positivity)
    have h5 := one_le_pow₀ (show 1 ≤ 1+x by linarith) (n := k+1)
    linarith only [h4,hL',Nat.cast_nonneg (α := ℝ) k,
      mul_le_mul_of_nonneg_left h5 (show 0 ≤ (k+2:ℝ) by positivity)]
  apply (mul_le_mul_of_nonneg_left (min_le_left ..) (keep_range hD).1).trans
  linarith only [mul_le_mul_of_nonneg_right h3 hx,
    mul_le_mul_of_nonneg_left h2 (keep_range hD).1]

lemma target_trivial (hD : 2 ≤ D) (hL : 0 ≤ L) (hL' : L ≤ 1) (hy : 0 ≤ y)
    (hr : 0 < r) (k : ℕ) :
    target (k+2) D r L y ≤ (k+2:ℝ)*y := by
  have hk := keep_range hD
  have hp : (r:ℝ) ≠ 0 := by positivity
  have h1 := curve_pos (k := k+2) (L := L) (by push_cast;linarith [Nat.cast_nonneg (α := ℝ) k])
    (Nat.cast_nonneg (α := ℝ) r) (by positivity : 0 ≤ y/(r:ℝ)^2)
  unfold target
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h1
    (pow_le_one₀ hk.1 hk.2)) (Nat.cast_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (min_le_right ..) (Nat.cast_nonneg _)).trans
  push_cast
  have e : (r:ℝ) * ((k+2-L)*r*(y/r^2)) = (k+2-L)*y := by
    field_simp
  linarith only [e,mul_nonneg hL hy]

end ExteriorEntropy
end

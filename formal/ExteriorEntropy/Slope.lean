import ExteriorEntropy.Curve

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {x y c b L : ℝ}

lemma curve_mono (hk : L ≤ (k+1:ℝ)) (hb : 0 ≤ b) (hy : 0 ≤ y) (hx : y ≤ x) :
    curve (k+1) b L y ≤ curve (k+1) b L x := by
  unfold curve
  rw [Nat.cast_succ]
  refine min_le_min ?_ (mul_le_mul_of_nonneg_left hx (mul_nonneg (sub_nonneg.mpr hk) hb))
  have ha : (k+1:ℝ)*(x-y) ≤ (1+x)^(k+1) - (1+y)^(k+1) := by
    have hu (n : ℕ) : (n:ℝ)*(x-y) ≤ (1+x)^n-(1+y)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,pow_succ,pow_succ]
        have hi := one_le_pow₀ (show 1 ≤ 1+y by linarith) (n := n)
        nlinarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by linarith),
          mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hx),
          mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hx)) (hy.trans hx)]
    simpa using hu (k+1)
  linarith only [ha,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hx)]

lemma slope_poly (k : ℕ) (b L : ℝ) (hy : 0 ≤ y) (hx : y ≤ x) :
    curve (k+1) b L x - curve (k+1) b L y ≤
      ((k+1:ℝ)*(1+x)^k-L)*(x-y) := by
  have h1 := diff_power k (show 0 ≤ 1+y by linarith) (show 1+y ≤ 1+x by linarith)
  unfold curve
  rw [Nat.cast_succ]
  by_cases ha : (1+y)^(k+1)-1-L*y ≤ (k+1-L)*b*y
  · rw [min_eq_left ha]
    linarith only [h1,min_le_left ((1+x)^(k+1)-1-L*x) (((k:ℝ)+1-L)*b*x)]
  have hp : 0 < y := lt_of_le_of_ne hy (by intro he; rw [←he] at ha;simp at ha)
  have h2 := diff_power k (show (0:ℝ) ≤ 1 by norm_num) (show 1 ≤ 1+y by linarith)
  rw [one_pow] at h2
  have h3 : ((k:ℝ)+1-L)*b ≤ ((k:ℝ)+1)*(1+x)^k-L := by
    apply le_of_mul_le_mul_right _ hp
    have h4 := pow_le_pow_left₀ (show 0 ≤ 1+y by positivity) (show 1+y ≤ 1+x by linarith) k
    linarith only [h2,not_le.mp ha, mul_le_mul_of_nonneg_left h4
      (show 0 ≤ (k+1:ℝ)*y by positivity)]
  rw [min_eq_right (not_le.mp ha).le]
  linarith only [mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hx),
    min_le_right ((1+x)^(k+1)-1-L*x) (((k:ℝ)+1-L)*b*x)]

lemma slope_linear (hk : L ≤ (k+1:ℝ)) (hb : 0 ≤ b) (hy : 0 ≤ y) (hx : y ≤ x) :
    curve (k+1) b L x - curve (k+1) b L y ≤
      (k+1:ℝ)*((k+1:ℝ)-L)*b*(x-y) := by
  rcases eq_or_lt_of_le hx with rfl|h
  · simp
  have hp := hy.trans_lt h
  let c := y/x
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one hp).mpr hx
  have he : c*x = y := div_mul_cancel₀ _ hp.ne'
  have ht := curve_scale hk hb hp.le hc hc'
  have h1 := diff_power k hc hc'
  simp only [one_pow,mul_one] at h1
  have h2 : curve (k+1) b L x ≤ ((k+1:ℝ)-L)*b*x := by
    simp [curve]
  have h3 : 0 ≤ curve (k+1) b L x :=
    curve_pos (by simpa using hk) hb hp.le
  have h4 := mul_le_mul_of_nonneg_right h1 h3
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (k+1:ℝ)*(1-c) by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hc'))
  rw [←he]
  linarith only [ht,h4,h5]

end ExteriorEntropy
end

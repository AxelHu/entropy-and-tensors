import ExteriorEntropy.Step

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {D i : ℕ} {L : ℝ}

/-- One projection, including both the integer rounding in the link
threshold and the loss of a half in the surviving family. -/
theorem bellman (hD : 2 ≤ D) (hr : start (k+2) D ≤ r)
    (hL : 0 ≤ L) (hL' : L ≤ 1) (hi : n ≤ i+(r+1)) (hin : i ≤ n) :
    r * score (k+2) D r n L ≤ r * score (k+2) D r i L +
      (k+2-L+(k+2:ℝ)*score (k+1) D (r-1) (n-n/D) 0) := by
  have hd := (start_lower _ _).trans hr
  have h2 : 2 ≤ r := by omega
  have hb : (2:ℝ) ≤ r := by exact_mod_cast h2
  have hs : (5:ℝ)^k ≤ (r:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (start_small k hD).trans hr
  have hx : density r i ≤ density r n := div_le_div_of_nonneg_right
    (by exact_mod_cast hin : (i:ℝ) ≤ n) (by positivity)
  have hc : 0 ≤ curve (k+1) ((r:ℝ)-1) 0 (density r n) :=
    curve_pos (by positivity) (by linarith) (density_pos ..)
  have hk := keep_range hD
  let E := (k+1)^2+(k+1)
  have h0 : 0 ≤ (k+2:ℝ)-L := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hG := gradient hL hL' hb hs (density_pos r i) hx
  have h3 := mul_le_mul_of_nonneg_left hG (mul_nonneg
    (Nat.cast_nonneg (α := ℝ) r) (pow_nonneg hk.1 ((k+2)^2)))
  have h4 := mul_le_mul_of_nonneg_right (time_scaled hD (by omega : D ≤ r) hi hin k)
    (add_nonneg h0 (mul_nonneg (by positivity : 0 ≤ (k+2:ℝ)) hc))
  have h5 := mul_le_mul_of_nonneg_right (pow_le_one₀ hk.1 hk.2 (n := E)) h0
  have h6 := mul_le_mul_of_nonneg_left (link_score hD h2 k n)
    (show 0 ≤ (k+2:ℝ) by positivity)
  unfold E at h5
  unfold score at h6 ⊢
  linarith only [h3,h4,h5,h6]

end ExteriorEntropy
end

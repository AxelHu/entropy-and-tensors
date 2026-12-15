import WeakEmbeddings.World

/-! The final numerical contradiction, with all endpoint and exceptional-page costs displayed. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings


lemma balance {k t v x o y c z a d l η : ℝ}
    (hk : 1 ≤ k) (ht : 0 < t) (hv : v ≤ t) (hx : c*t ≤ x)
    (hc : 0 ≤ c) (hz : 0 < z) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hl : 0 ≤ l) (hη : 0 ≤ η) (he : 10*d*η ≤ z)
    (hk' : a ≤ z*k) (ht' : 4*o + 5*d*l < z*t)
    (hy : y ≤ l+2*η*t)
    (hh : 4*k*(x-o)+16*z*k*t ≤ v*((c+z)*(4*k)+a)+(4*k+1)*d*y) : False := by
  have hkp := zero_lt_one.trans_le hk
  have h₁ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ (c+z)*(4*k)+a by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hy
    (show 0 ≤ (4*k+1)*d by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (show 4*k+1 ≤ 5*k by linarith only [hk])
    (show 0 ≤ d*(l+2*η*t) by positivity)
  linarith only [hh,h₁,h₂,h₃,mul_le_mul_of_nonneg_left hx hkp.le,
    mul_le_mul_of_nonneg_right he (mul_pos hkp ht).le,
    mul_le_mul_of_nonneg_right hk' ht.le,mul_lt_mul_of_pos_right ht' hkp,
    mul_pos (mul_pos hz hkp) ht]

lemma profitable {t l y z w u c n η : ℝ} (ht : 0 ≤ t) (hn : u+n = t)
    (hη : η ≤ 1/100) (hy : y ≤ η*t) (hz : z ≤ η*t)
    (hw : w ≤ (1/8)*t+c) (hh : 4*(l+c+n) ≤ t) :
    t/2 + l + 5*y + z + w ≤ u := by
  linarith only [ht,hn,hy,hz,hw,hh,mul_le_mul_of_nonneg_right hη ht]

lemma credits {η : ℝ} (hη : 0 < η) (L : ℕ) :
    ∃ ε > (0:ℝ), ε ≤ η ∧ ((L:ℝ)+1)*ε ≤ η := by
  have h : (0:ℝ) < (L:ℝ)+1 := by positivity
  exact ⟨η/(L+1),div_pos hη h,div_le_self hη.le
    (by linarith only [Nat.cast_nonneg (α:=ℝ) L]),
    (mul_div_cancel₀ η h.ne').le⟩

end WeakEmbeddings

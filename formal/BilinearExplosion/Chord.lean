import BilinearExplosion.Spectrum

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

/-- Equality transfer along a chord. -/
lemma chord {B C f M : ℝ} (hf : f ≤ M) (hν : 0 < ν) (hX : 0 ≤ F) (hB : F ≤ B)
    (hK : 0 ≤ k) (hC : 0 ≤ C)
    (h1 : 2*F ≤ ν*k) (h2 : ν*z ≤ 2*B)
    (hi : M ≤ f + a*F - C*k) (he : f + a*B - C*z < M) :
    f = M ∧ F = 0 ∧ C*k = 0 := by
  have hB0 : 0 ≤ B := hX.trans hB
  have h3 : z*F ≤ k*B := by
    apply le_of_mul_le_mul_left _ hν
    nlinarith only [mul_le_mul_of_nonneg_right h2 hX,mul_le_mul_of_nonneg_right h1 hB0]
  have hx : F = 0 := by
    by_contra H
    have hF := lt_of_le_of_ne hX (Ne.symm H)
    nlinarith only [mul_lt_mul_of_pos_right he hF,mul_le_mul_of_nonneg_right hi hB0,
      mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hf),
      mul_le_mul_of_nonneg_left h3 hC]
  rw [hx,mul_zero] at hi
  exact ⟨by linarith [mul_nonneg hC hK],hx,by linarith [mul_nonneg hC hK]⟩

lemma parabola (hl : 3 ≤ l) (hh : H^2+2*H=l) (hh₀ : 0 ≤ H) :
    1 ≤ H ∧ H ≤ (l+1)/4 := by
  refine ⟨?_, by nlinarith [sq_nonneg (H-1)]⟩
  by_contra! h
  nlinarith

lemma small_k (hl : 3 ≤ l) (hk : k ≤ 2) (hk₀ : 0 ≤ k) :
    scalarTerm l d k ≤ k*(d-(l+1)/4) := by
  rw [scalarTerm,if_pos hk]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hk₀ (sub_nonneg.mpr hk))]

lemma scalar_low (hl : 3 ≤ l) (hh : H^2+2*H=l) (hh₀ : 0 ≤ H) (hk₀ : 0 ≤ k) :
    scalarTerm l d k ≤ -(H-d)*k := by
  by_cases hk : k ≤ 2
  · nlinarith only [small_k (d := d) hl hk hk₀,
      mul_le_mul_of_nonneg_right (parabola hl hh hh₀).2 hk₀]
  rw [scalarTerm,if_neg hk]
  nlinarith only [hh,sq_nonneg (k-1-H)]

lemma scalar_mid (hl : 3 ≤ l) (hh : H^2+2*H=l) (hh₀ : 0 ≤ H)
    (hd₀ : H ≤ d) (hd₁ : d ≤ (l+1)/4) (hk₀ : 0 ≤ k) :
    scalarTerm l d k ≤ ((1+d)^2-(l+1))/2 := by
  by_cases hk : k ≤ 2
  · nlinarith only [small_k (d := d) hl hk hk₀,hh,
      mul_nonneg hk₀ (sub_nonneg.mpr hd₁),
      mul_nonneg (sub_nonneg.mpr hd₀) (by linarith : 0 ≤ d+H+2)]
  rw [scalarTerm,if_neg hk]
  nlinarith only [sq_nonneg (k-1-d)]

end BilinearExplosion.Peak
end

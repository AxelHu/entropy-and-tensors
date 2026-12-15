import BilinearTails.WidthTwo

noncomputable section
namespace BilinearBulk

variable {ρ u v W H D e r p α a b k c : ℝ}

def third (r ρ e u W D : ℝ) : ℝ :=
  -D/2 - (e-ρ)*W - (e-ρ)^2 + 3*ρ^2/2 - ρ*r + 3*u^2/2 + 3*e - 3*(ρ-u)/2


/-- Three old sites. The estimate for inverted levels e<ρ charges
all three intersection losses, not just the smallest one. -/
theorem three_extension (hr : ρ ≤ r/2+3/2) (hu : 0 ≤ u) (hl : u ≤ ρ)
    (hv : ρ-e ≤ u) (hW : 0 ≤ W)
    (h₁ : ρ ≤ e → 3*u^2 ≤ D)
    (h₂ : e < ρ → W ≤ r-2*u ∧ 3*u*(r-u) ≤ D) :
    third r ρ e u W D ≤ -ρ*r/4 + 7*ρ + 9/4 := by
  have hp := hu.trans hl
  have a := mul_le_mul_of_nonneg_left hr hp
  unfold third
  rcases le_or_gt ρ e with h|h
  · nlinarith only [hp,hl,a,h₁ h,mul_nonneg (sub_nonneg.mpr h) hW,sq_nonneg (e-ρ-3/2)]
  have D' := h₂ h
  have b := mul_le_mul_of_nonneg_right hv hW
  have c := mul_le_mul_of_nonneg_left D'.1 hu
  have d := mul_le_mul_of_nonneg_left (hl.trans hr) hu
  nlinarith only [h,hp,hl,a,b,c,d,D'.2,sq_nonneg (e-ρ)]

lemma three_zero (D e r W : ℝ) (he : 0 ≤ e) (hW : 0 ≤ W) :
    third r 0 e 0 W D ≤ -D/2+9/4 := by
  unfold third
  nlinarith only [sq_nonneg (e-3/2),mul_nonneg he hW]

end BilinearBulk

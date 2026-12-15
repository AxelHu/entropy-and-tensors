import BilinearTails.BalancedForm

noncomputable section
namespace BilinearTails.Window

variable {l β d s F b k K f x z p φ u w h : ℝ}


def dualTerm (l d K : ℝ) := K*(1-d)/2 + K^2*(l-3)/(8*(l+1))

lemma balanced_dual (hl : 3 ≤ l) (hs : 0 ≤ s) (he : s = l-d)
    (hu : (l+1)/4 ≤ d) (hK : 0 ≤ K) (hK' : K ≤ l+1)
    (hb : 2*l*b ≤ s*K) (hb' : 2*l*b ≤ s^2)
    (hp : φ ≤ -s*(s-β) + (2*l-2*β-1)*b + dualTerm l d K)
    (hβ : β ≤ 1) :
    φ ≤ -s*(s-β) ∨ φ*l ≤ -(1-β)*d*(l-d) := by
  let D := (l+1)/4
  have g : 0 < l := by linarith
  have g' : 0 < l+1 := by linarith
  have a : dualTerm l d K ≤ -(d-D)*K/2 := by
    unfold dualTerm D
    field_simp
    linarith only [mul_nonneg (mul_nonneg hK (sub_nonneg.mpr hK')) (sub_nonneg.mpr hl)]
  have H : φ* (2*l) ≤ (-s*(s-β))* (2*l) +
      ((2*l-2*β-1)*s - (d-D)*l)*s ∨ φ ≤ -s*(s-β) := by
    have HH : φ ≤ -s*(s-β) + (2*l-2*β-1)*b - (d-D)*K/2 := by linarith
    have h := mul_le_mul_of_nonneg_right HH (by linarith : 0 ≤ 2*l)
    by_cases h' : K ≤ s
    · have v := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 2*l-2*β-1)
      rcases le_total 0 ((2*l-2*β-1)*s-(d-D)*l) with hr | hr
      · left;linarith only [h,v,mul_le_mul_of_nonneg_left h' hr]
      · right
        apply le_of_mul_le_mul_right _ (show 0 < 2*l by positivity)
        linarith only [h,v,mul_nonpos_of_nonpos_of_nonneg hr hK]
    left
    have v := mul_le_mul_of_nonneg_left hb' (by linarith : 0 ≤ 2*l-2*β-1)
    linarith only [h,v,mul_le_mul_of_nonneg_left (le_of_not_ge h')
      (mul_nonneg (show 0 ≤ d-D from sub_nonneg.mpr hu) g.le)]
  rcases H with h|h
  · right
    unfold D at h
    have v := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hs) (show 0 ≤ d-l/4 by linarith)
    subst s
    linarith only [h,v]
  exact Or.inl h

open BilinearExplosion.Peak

theorem balanced_large (hl : 3 ≤ l) (hs : 0 ≤ s) (he : s = l-d)
    (hd : 0 < d) (hβ : β ≤ 1)
    (hk : 0 ≤ k) (hF : 0 ≤ F) (hF' : 2*l*F ≤ (l+1)*d^2) (hF'' : 2*l*F ≤ (l+1)*d*k)
    (hp : φ ≤ fval l β d + (2*l-2*β-1)*F + scalarTerm l d k)
    (hK : 0 ≤ K) (hK' : K ≤ l+1) (hb : 2*l*b ≤ s*K) (hb' : 2*l*b ≤ s^2)
    (hp' : φ ≤ -s*(s-β) + (2*l-2*β-1)*b + dualTerm l d K) :
    φ ≤ fval l β d ∨ φ ≤ -s*(s-β) ∨ φ*l ≤ -(1-β)*d*(l-d) := by
  rcases le_total d ((l+1)/4) with h|h
  · rcases le_or_gt k 2 with u|u
    · exact (scalar_small hl hd h hk u hF hF' hF'' hp).imp id Or.inr
    · exact Or.inr (Or.inr (scalar_large hl h u hβ hF' hp))
  exact Or.inr (balanced_dual hl hs he h hK hK' hb hb' hp' hβ)


end BilinearTails.Window
end

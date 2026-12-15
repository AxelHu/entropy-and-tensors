import BilinearTails.Curve

noncomputable section
namespace BilinearTails.Window

variable {l β d s F b k K f x z p φ u w h : ℝ}


open BilinearExplosion.Peak

lemma scalar_small (hl : 3 ≤ l) (hd : 0 < d)
    (hu : d ≤ (l+1)/4) (hk : 0 ≤ k) (hk' : k ≤ 2)
    (hF : 0 ≤ F) (hF' : 2*l*F ≤ (l+1)*d^2) (hF'' : 2*l*F ≤ (l+1)*d*k)
    (hp : φ ≤ fval l β d + (2*l-2*β-1)*F + scalarTerm l d k) :
    φ ≤ fval l β d ∨ φ*l ≤ -(1-β)*d*(l-d) := by
  let D := (l+1)/4
  have hg : 0 < l := by linarith
  have hg' : 0 < l+1 := by linarith
  let A := (2*l-2*β-1)*(l+1)*d-2*l*(D-d)
  let u := 2*l*F/((l+1)*d)
  have h₀ : 0 ≤ u := by unfold u; positivity
  have h₁ : u ≤ d := by
    unfold u
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₂ : u ≤ k := by
    unfold u
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₃ : u*((l+1)*d) = 2*l*F := by
    unfold u
    rw [div_mul_cancel₀ _ (by positivity)]
  have a : (φ-fval l β d)*(2*l) ≤ A*u := by
    unfold A
    have h := mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hk (sub_nonneg.mpr hk'))
    rw [scalarTerm,if_pos hk'] at hp
    have b : φ-fval l β d ≤ (2*l-2*β-1)*F - (D-d)*u := by
      have c := mul_nonneg (show 0 ≤ D-d from sub_nonneg.mpr hu) (sub_nonneg.mpr h₂)
      unfold D at *
      linarith only [c,h,hp]
    have e := congrArg ((2*l-2*β-1)*·) h₃
    linarith only [e,mul_le_mul_of_nonneg_right b (show 0 ≤ 2*l by linarith)]
  by_cases hA : A ≤ 0
  · left
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (a.trans (mul_nonpos_of_nonpos_of_nonneg hA h₀))
      (by positivity))
  right
  have y := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hd.le)
     (show 0 ≤ l-2*d by linarith)
  have v := a.trans (mul_le_mul_of_nonneg_left h₁ (le_of_not_ge hA))
  unfold A D fval at v
  linarith only [v,y]

lemma scalar_large (hl : 3 ≤ l)
    (hu : d ≤ (l+1)/4) (hk : 2 < k) (hβ : β ≤ 1)
    (hF : 2*l*F ≤ (l+1)*d^2)
    (hp : φ ≤ fval l β d + (2*l-2*β-1)*F + scalarTerm l d k) :
    φ*l ≤ -(1-β)*d*(l-d) := by
  rw [scalarTerm,if_neg hk.not_ge] at hp
  unfold fval at hp
  have a := mul_le_mul_of_nonneg_left hF (by linarith : 0 ≤ 2*l-2*β-1)
  have b := mul_nonneg (by linarith : 0 ≤ l-d) (by linarith : 0 ≤ l-3*d)
  have c := mul_nonneg (by linarith : 0 ≤ l) (sq_nonneg (k-1-d))
  linarith only [mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ l),a,b,c]


end BilinearTails.Window
end

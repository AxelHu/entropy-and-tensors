import BilinearExplosion.Spectrum

noncomputable section
namespace BilinearTails.Window

variable {l β d s F b k K f x z p φ u w h : ℝ}


def fval (l β d : ℝ) := β*d - (l+1-β)*d^2

/-- The price per unit of scalar rank, after using k ≤ 2d
    and the balanced slope. Width l is number of sites minus one. -/
def gap (l β d : ℝ) :=
  (l-1)/2 - (l+1)*(5*l-4*β-2)*d/(4*l)

lemma take_rank (hl : 3 ≤ l) (hk : k ≤ 2*d) (hk' : 0 ≤ k) :
    (2*l-2*β-1)*(l+1)*d*k/(2*l)+k*(d-(l-1)/2)+(l-3)*k^2/8 ≤
        -gap l β d*k := by
  have g : 0 < l := by linarith
  have a : (2*l-2*β-1)*(l+1)*d*k/(2*l)+k*(d-(l-1)/2)+(l-3)*k^2/8 =
      -gap l β d*k - (l-3)*k*(2*d-k)/8 := by
    unfold gap
    field_simp
    ring
  rw [a]
  exact sub_le_self _ (by
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hk') (by linarith))
      (by norm_num))

theorem gain (hl : 3 ≤ l) (hd : 0 ≤ d) (hβ' : β ≤ 1)
    (hu : (l+1-β)*d < β) :
    β - (l+1-β)*d < 2*gap l β d := by
  have g : 0 < l := by linarith
  have h : l*d < β := by nlinarith only [hu,mul_nonneg (by linarith : 0 ≤ 1-β) hd]
  have c : 0 < 2*l^2-l-2 := by nlinarith
  have i : 0 < 3*l^2-l-6 := by nlinarith
  have j : 0 < 3*l^2-l-6 + (1-β)*(2*l+4) :=
    add_pos_of_pos_of_nonneg i (mul_nonneg (by linarith) (by linarith))
  have e : 0 < 2*l*(l-1-β)-(3*l^2-l-6 + (1-β)*(2*l+4))*d := by
    have u := mul_nonneg (sub_nonneg.mpr hl) c.le
    have v := mul_nonneg (by linarith : 0 ≤ 1-β) (by nlinarith : 0 ≤ 2*l^2-2*l-4)
    have y := mul_lt_mul_of_pos_left h j
    apply pos_of_mul_pos_left _ g.le
    nlinarith only [u,v,y,mul_nonneg (sub_nonneg.mpr hβ') j.le]
  unfold gap
  field_simp
  linarith

theorem pay (hl : 3 ≤ l) (hβ' : β ≤ 1)
    (hu : (l+1-β)*d < β) (hx : 0 ≤ x) (hx' : x ≤ d) (hk : 2*(d-x) ≤ k) :
    fval l β d - gap l β d * k ≤
        fval l β x - (2*gap l β d - (β-(l+1-β)*d))*k/2 := by
  have h := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hu.le)
  have hh := mul_nonneg (mul_nonneg (by linarith : 0 ≤ l+1-β) hx) (sub_nonneg.mpr hx')
  unfold fval
  linarith


end BilinearTails.Window
end

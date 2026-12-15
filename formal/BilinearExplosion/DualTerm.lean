import BilinearExplosion.Penalty

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

def bracket (l β d x : ℝ) := (2*l-2*β-1)*x - (d-(l+1)/4)
def margin (l d : ℝ) := (l-3)*(d-l/4)/l

lemma dual_line (hl : 3 ≤ l) (hk : 0 ≤ K) (ht : K ≤ l+1) :
    2*dualTerm l d K ≤ -K*(d-(l+1)/4) := by
  have hl₀ : 0 < l+1 := by linarith
  unfold dualTerm
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hk (sub_nonneg.mpr ht))]

variable (p : Shape l β d s g h x y)
include p

lemma Shape.score (w : Witnesses l β d s g h x y F b k K u v φ)
    (hd : (l+1)/4 ≤ d) :
    2*φ ≤ -2*s*(s-β)+bracket l β d x*u+bracket l β d y*v := by
  have hL : 0 ≤ 2*l-2*β-1 := by linarith [p.large,p.b1]
  unfold bracket
  nlinarith only [w.dual,mul_le_mul_of_nonneg_left w.joint hL,
    dual_line (d:=d) p.large w.K0 w.K1,
    mul_le_mul_of_nonneg_right w.rank (sub_nonneg.mpr hd)]

lemma Shape.first (w : Witnesses l β d s g h x y F b k K u v φ)
    (hd : (l+1)/4 ≤ d) (hφ : best l β ≤ φ) :
    0 < bracket l β d x := by
  by_contra! hi
  have hj : bracket l β d y ≤ bracket l β d x := by
    unfold bracket
    gcongr
    · linarith [p.large,p.b1]
    linarith [p.gap,p.order]
  have hs : 0 ≤ s := by linarith [p.enough,p.b0]
  nlinarith only [hφ,p.win,p.score w hd,mul_nonpos_of_nonpos_of_nonneg hi w.u0,
    mul_nonpos_of_nonpos_of_nonneg (hj.trans hi) w.v0,mul_nonneg hs (sub_nonneg.mpr p.enough)]

lemma Shape.even_score :
    -2*s*(s-β)+bracket l β d x*(h*x)+bracket l β d y*((l-h)*y) ≤
    -2*s*(s-1)+bracket l 1 d x*(h*x)+bracket l 1 d y*((l-h)*y) := by
  have hy : y ≤ 1 := by linarith [p.upper,p.gap,p.order]
  have hh : h*x^2 + (l-h)*y^2 ≤ s := by
    rw [p.total]
    nlinarith only [mul_nonneg (show 0 ≤ h by linarith [p.h0])
      (mul_nonneg p.x0 (sub_nonneg.mpr p.upper)),mul_nonneg
      (show 0 ≤ l-h by linarith [p.h1]) (mul_nonneg p.lower (sub_nonneg.mpr hy))]
  unfold bracket
  nlinarith only [mul_nonneg (sub_nonneg.mpr p.b1) (sub_nonneg.mpr hh)]

lemma Shape.margin_small (hd : (l+1)/4 ≤ d) : (l-3)/(4*l) ≤ margin l d := by
  have hl : 0 < l := by linarith [p.large]
  unfold margin
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr p.large) (sub_nonneg.mpr hd)]

end BilinearExplosion.Peak
end

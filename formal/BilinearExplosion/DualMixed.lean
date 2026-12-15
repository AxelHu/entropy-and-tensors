import BilinearExplosion.DualActive

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

def splitCredit (l d g h : ℝ) := (2*l-3)*(l-h)*g/l-margin l d

variable (p : Shape l 1 d s g h x y)
include p

lemma Shape.mix_eq :
    -2*s*(s-1)+bracket l 1 d x*(h*x) =
      h*x*splitCredit l d g h - 2*(l-h)*y*(s-1) := by
  have hl : 0 < l := by linarith [p.large]
  rw [show d=l-s by linarith [p.mass],p.total,p.gap]
  unfold bracket splitCredit margin
  field_simp
  ring

lemma Shape.ycost : 0 ≤ 2*(l-h)*y*(s-1) := by
  have h₁ := p.h1
  have hs := p.enough
  have hy := p.lower
  have hu : 0 ≤ l-h := by linarith
  have hv : 0 ≤ s-1 := by linarith
  positivity

lemma Shape.mass_bound (hi : 0 < -2*s*(s-1)+bracket l 1 d x*(h*x))
    (hy : bracket l 1 d y ≤ 0) : 2*(s-1) < (2*l-3)*g := by
  have hx : bracket l 1 d x ≤ (2*l-3)*g := by
    unfold bracket at *
    rw [p.gap]
    linarith
  have hu : h*x ≤ s := by
    rw [p.total]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [p.h1]) p.lower)
  by_contra! hq
  nlinarith only [hi,mul_le_mul_of_nonneg_right hx (mul_nonneg
    (show 0 ≤ h by linarith [p.h0]) p.x0),
    mul_le_mul_of_nonneg_right hq (mul_nonneg (show 0 ≤ h by linarith [p.h0]) p.x0),
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr p.enough)]

lemma Shape.mix_large (hl : 5 ≤ l) (hs : 2*(s-1) < (2*l-3)*g) :
    splitCredit l d g h < 0 := by
  have h₀ : 0 < l := by linarith
  have hh : 2*(2*l-3)*(3*l-5) < (l-3)*(3*l-4)*(l+2) := by
    nlinarith only [pow_nonneg (sub_nonneg.mpr hl) 3,sq_nonneg (l-5),hl]
  have hj : 0 ≤ 2*(2*l-3)*(3*l-5) :=
    mul_nonneg (by linarith) (by linarith)
  have hx : 2*(2*l-3)*(3*l-5)*g < (l-3)*(3*l-4) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ l+2 by linarith)
    nlinarith only [hh,mul_le_mul_of_nonneg_left (p.g4 (by linarith)) hj]
  rw [splitCredit,margin]
  have hm : 2*(l-d-1) < (2*l-3)*g := by linarith [p.mass]
  field_simp
  nlinarith only [hx,mul_lt_mul_of_pos_left hm (by linarith : 0 < l-3),
    mul_nonneg (sub_nonneg.mpr p.h0) (mul_nonneg (by linarith : 0 ≤ 2*l-3) p.order)]

end BilinearExplosion.Peak
end

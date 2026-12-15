import BilinearExplosion.Geometry

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

variable (p : Shape l β d s g h x y)
include p

lemma Shape.csmall (hl : l = 3) : cost l g ≤ 4/81 := by
  have h0 := p.order
  have hg := p.g3 hl
  subst l
  unfold cost
  nlinarith

lemma Shape.cfour (hl : l = 4) : cost l g ≤ 5/96 := by
  have h0 := p.order
  have hg := p.g4 hl.ge
  subst l
  unfold cost
  nlinarith

lemma Shape.cg (hl : 5 ≤ l) : g ≤ 1/7 := by
  nlinarith only [p.g4 (by linarith),mul_nonneg (sub_nonneg.mpr hl) p.order]

lemma Shape.cd (hl : 5 ≤ l) : cost l g ≤ d/7 := by
  unfold cost
  rw [div_le_iff₀ (by linarith : 0 < l)]
  calc
    _ ≤ l*((l-1)*g)*g := by
      nlinarith only [mul_nonneg (show 0 ≤ l-1 by linarith) (sq_nonneg g)]
    _ ≤ l*d*(1/7) := mul_le_mul (mul_le_mul_of_nonneg_left p.gd (by linarith))
        (p.cg hl) p.order (by nlinarith [p.nonneg])
    _ = _ := by ring

lemma Shape.cmid (hl : 5 ≤ l) : cost l g ≤ 1/7 := by
  have h₀ : 0 ≤ (l-1)*g := mul_nonneg (by linarith) p.order
  have h₁ : (l-1)*g ≤ 1 := by linarith [p.g4 (by linarith),p.order]
  have h₂ := mul_le_mul h₁ (p.cg hl) p.order zero_le_one
  unfold cost
  rw [div_le_iff₀ (by linarith : 0 < l)]
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ l by linarith),
    mul_nonneg h₀ p.order]

lemma Shape.cdual : 8*l*cost l g < l-1 := by
  have h₀ := p.large
  rcases p.width with h₃|h₄|h₅
  · have h₁ := p.csmall h₃; rw [h₃] at *; linarith
  · have h₁ := p.cfour h₄; rw [h₄] at *; linarith
  have hx := p.g4 (by linarith)
  have hy : (8*l-12)*g^2 < 1 := by
    by_cases h : g = 0
    · simp [h]
    have hu : 0 < ((l+2)^2-(8*l-12))*g^2 :=
      mul_pos (by nlinarith [sq_nonneg (l-2)]) (sq_pos_of_ne_zero h)
    have hl : 0 ≤ (l+2)*g := mul_nonneg (by linarith) p.order
    nlinarith
  have hL : 0 < l-1 := by linarith
  unfold cost
  field_simp
  linarith only [hy]

end BilinearExplosion.Peak
end

import BilinearExplosion.Spectrum

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

variable (p : Shape l β d s g h x y)
include p

lemma Shape.large : 3 ≤ l := by rcases p.width with A|A|A <;> linarith
lemma Shape.b1 : β ≤ 1 := by rcases p.parity with A|A <;> linarith
lemma Shape.b0 : 0 < β := by rcases p.parity with A|A <;> linarith
lemma Shape.x0 : 0 ≤ x := by linarith [p.lower,p.gap,p.order]
lemma Shape.h0 : 1 ≤ h := by rcases p.mult with A|A <;> linarith [p.large]
lemma Shape.h1 : 1 ≤ l-h := by rcases p.mult with A|A <;> linarith [p.large]
lemma Shape.win : 0 < best l β := by
  unfold best
  have := p.b0
  have ha : 0 < l+1-β := by linarith [p.large,p.b1]
  positivity

lemma Shape.midpoint : 1 ≤ l*(1-(l-1)*g)^2 ∧ 0 < 1-(l-1)*g := by
  have hl := p.large
  have aux (z : ℝ) (hz : 0 ≤ z) (he : 1 ≤ 4*l*z*(1-z-(l-1)*g)) :
      1 ≤ l*(1-(l-1)*g)^2 ∧ 0 < 1-(l-1)*g := by
    have h₁ : 0 < 1-z-(l-1)*g := pos_of_mul_pos_right (by linarith : 0 <
      4*l*z*(1-z-(l-1)*g)) (by nlinarith)
    exact ⟨by nlinarith only [he,mul_nonneg (show 0 ≤ l by linarith) (sq_nonneg (2*z-(1-(l-1)*g)))],by linarith⟩
  rcases p.split with hg|⟨_,h₁,h₂⟩
  · simp [hg]; linarith
  rcases p.mult with hh|hh
  · exact aux (1-x) (by linarith [p.upper]) (by linarith [h₁ hh])
  exact aux y p.lower (h₂ hh)

lemma Shape.g3 (hl : l = 3) : g ≤ 2/9 := by
  obtain ⟨ha,hb⟩ := p.midpoint
  subst l
  by_contra! hc
  nlinarith

lemma Shape.g4 (hl : 4 ≤ l) : (l+2)*g ≤ 1 := by
  obtain ⟨ha,hb⟩ := p.midpoint
  by_contra! hc
  have hx : (l+2)*(1-(l-1)*g) < 3 := by
    nlinarith only [mul_pos (show 0 < l-1 by linarith) (sub_pos.mpr hc)]
  have hx₀ := mul_pos (show 0 < l+2 by linarith) hb
  have he : ((l+2)*(1-(l-1)*g))^2 < 3^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (l+2)),
    mul_lt_mul_of_pos_left he (show 0 < l by linarith),
    mul_nonneg (show 0 ≤ l-1 by linarith) (sub_nonneg.mpr hl)]

end BilinearExplosion.Peak
end

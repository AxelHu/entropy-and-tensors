import BilinearExplosion.Shape

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

variable (p : Shape l β d s g h x y)
include p

lemma Shape.gap_le : (l-1)*(1-y) ≤ d := by
  have he : d = l*(1-y)-h*g := by rw [p.gap]; linarith [p.total,p.mass]
  rw [he]
  rcases p.mult with hh|hh
  · rw [hh]; nlinarith [p.gap,p.upper]
  rw [hh]
  rcases p.split with hg|⟨_,_,h₂⟩
  · rw [hg]; nlinarith [p.gap,p.order,p.upper]
  have h₁ : 0 < 1-y-(l-1)*g := pos_of_mul_pos_right (by linarith [h₂ hh] :
      0 < 4*l*y*(1-y-(l-1)*g)) (by nlinarith [p.large,p.lower])
  linarith

lemma Shape.gd : (l-1)*g ≤ d := by
  exact (mul_le_mul_of_nonneg_left (by linarith [p.gap,p.upper] : g ≤ 1-y)
    (by linarith [p.large] : 0 ≤ l-1)).trans p.gap_le

lemma Shape.simple_width : (l-1)*(d+1-y) ≤ l*d := by linarith [p.gap_le]

lemma Shape.split_far (hg : g ≠ 0) : β = 1 ∧ 1 ≤ 4*d := by
  obtain ⟨hb,h₁,h₂⟩ := p.split.resolve_left hg
  refine ⟨hb,?_⟩
  have he : d = l*(1-y)-h*g := by rw [p.gap]; linarith [p.total,p.mass]
  have hl := p.large
  rcases p.mult with hh|hh
  · have hL : 0 ≤ l*(1-x) := by nlinarith [p.upper]
    have hR : x-(l-1)*g ≤ 1 := by nlinarith [p.upper,p.order]
    have hy : l*(1-x) ≤ d := by
      rw [he,hh]
      nlinarith [p.order,p.gap,mul_nonneg (by linarith : 0 ≤ l-1) p.order,
        congrArg (fun c => l*c) p.gap]
    nlinarith only [h₁ hh,hy,mul_le_mul_of_nonneg_left hR hL]
  have hL : 0 ≤ l*y := by nlinarith [p.lower]
  have hx : 0 < 1-y-(l-1)*g := pos_of_mul_pos_right (by linarith [h₂ hh] :
      0 < 4*l*y*(1-y-(l-1)*g)) (by nlinarith)
  have hy : l*(1-y-(l-1)*g) ≤ d := by
    rw [he,hh]
    nlinarith only [mul_nonneg (sq_nonneg (l-1)) p.order]
  nlinarith only [h₂ hh,hy,mul_le_mul_of_nonneg_left
    (show y ≤ 1 by linarith [p.gap,p.upper,p.order]) (mul_nonneg (by linarith : 0 ≤ l) hx.le)]

lemma Shape.balanced_centre (he : d = centre l β) : g = 0 := by
  by_contra H
  obtain ⟨hb,hg⟩ := p.split_far H
  unfold centre at he
  rw [hb,add_sub_cancel_right,eq_div_iff (by linarith [p.large] : 2*l≠0)] at he
  nlinarith only [he,mul_le_mul_of_nonneg_right p.large p.nonneg,hg]

lemma Shape.equal_width (he : g = 0) : l*(d+1-y) = (l+1)*d := by
  have H : x = y := by linarith [p.gap]
  have ht := p.total
  rw [H] at ht
  linarith [p.mass]

end BilinearExplosion.Peak
end

import BilinearExplosion.DualTerm

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

variable (p : Shape l β d s g h x y)
include p

lemma Shape.sum_eq :
    -2*s*(s-1)+bracket l 1 d x*(h*x)+bracket l 1 d y*((l-h)*y) =
      -margin l d * s + 2*cost l g := by
  have hl : 0 < l := by linarith [p.large]
  rw [show d=l-s by linarith [p.mass],p.total,p.gap]
  unfold bracket margin cost
  rcases p.mult with hh|hh <;> rw [hh] <;> field_simp <;> ring

lemma Shape.all_lt (hd : (l+1)/4 ≤ d) :
    -margin l d * s + 2*cost l g < 2*best l β := by
  have hl : 0 < l := by linarith [p.large]
  have hm : 0 ≤ margin l d := by
    have hh : 0 ≤ l-3 := by linarith [p.large]
    exact (show 0 ≤ (l-3)/(4*l) by positivity).trans (p.margin_small hd)
  rcases p.split with hg|⟨hb,_⟩
  · have hs : 0 ≤ s := by linarith [p.enough,p.b0]
    rw [show cost l g = 0 by simp [cost,hg]]
    nlinarith only [mul_nonneg hm hs,p.win]
  have hs : 1 ≤ s := by linarith [p.enough]
  have he : (l-3)/(4*l) ≤ margin l d * s := by
    exact (p.margin_small hd).trans (le_mul_of_one_le_right hm hs)
  rw [hb,best,add_sub_cancel_right]
  rw [div_le_iff₀ (by linarith : 0 < 4*l)] at he
  field_simp
  linarith only [he,p.cdual]

lemma Shape.active (w : Witnesses l β d s g h x y F b k K u v φ)
    (hd : (l+1)/4 ≤ d) (hφ : best l β ≤ φ) : bracket l β d y < 0 := by
  by_contra! hy
  have hx := p.first w hd hφ
  linarith only [hφ,p.score w hd,mul_le_mul_of_nonneg_left w.u1 hx.le,
    mul_le_mul_of_nonneg_left w.v1 hy,p.even_score,p.sum_eq,p.all_lt hd]

lemma Shape.mixed (w : Witnesses l β d s g h x y F b k K u v φ)
    (hd : (l+1)/4 ≤ d) (hφ : best l β ≤ φ) : g ≠ 0 ∧ β = 1 := by
  have hx := p.first w hd hφ
  have hy := p.active w hd hφ
  have hg : g ≠ 0 := by
    intro hh
    rw [show x = y by linarith [p.gap]] at hx
    linarith
  exact ⟨hg,(p.split_far hg).1⟩

end BilinearExplosion.Peak
end

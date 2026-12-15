import BilinearExplosion.SmallSplit

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

variable (p : Shape l 1 d s g h x y)
include p

lemma Shape.mix_four (hl : l = 4) (hs : 2*(s-1) < (2*l-3)*g) :
    h*x*splitCredit l d g h - 2*(l-h)*y*(s-1) < 2*best l 1 := by
  have hg := p.g4 hl.ge
  have ht := p.total
  have he := p.mass
  have ho := p.ycost
  subst l
  unfold best
  have h₀ : s ≤ 17/12 := by linarith
  rcases p.mult with hh|hh
  · rw [hh] at ht
    have hx : x ≤ 23/48 := by linarith [p.gap]
    have hu : splitCredit 4 d g h ≤ 11/48 := by rw [hh]; unfold splitCredit margin; linarith
    have hk := mul_le_mul_of_nonneg_left hu p.x0
    rw [hh] at hk ho ⊢
    nlinarith only [ho,hk,hx]
  have hu : splitCredit 4 d g h ≤ 0 := by rw [hh]; unfold splitCredit margin; linarith
  nlinarith only [ho,mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (show 0 ≤ h by linarith) p.x0) hu]

lemma Shape.no_split (hg : g ≠ 0) (hy : bracket l 1 d y ≤ 0)
    (hp : 2*best l 1 ≤ -2*s*(s-1)+bracket l 1 d x*(h*x)) : False := by
  have hs := p.mass_bound (by linarith [p.win]) hy
  rw [p.mix_eq] at hp
  rcases p.width with hl|hl|hl
  · exact (p.mix_three hl hg).not_ge hp
  · exact (p.mix_four hl hs).not_ge hp
  nlinarith only [p.win,p.ycost,hp,mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (show 0 ≤ h by linarith [p.h0]) p.x0) (p.mix_large hl hs).le]

omit p in
theorem dual_peak (p : Shape l β d s g h x y) (w : Witnesses l β d s g h x y F b k K u v φ)
    (hφ : best l β ≤ φ) (hd : (l+1)/4 ≤ d) : False := by
  obtain ⟨hg,hβ⟩ := p.mixed w hd hφ
  subst β
  have hy := p.active w hd hφ
  apply p.no_split hg hy.le
  nlinarith only [hφ,p.score w hd,mul_le_mul_of_nonneg_left w.u1 (p.first w hd hφ).le,
    mul_nonpos_of_nonpos_of_nonneg hy.le w.v0]

end BilinearExplosion.Peak
end

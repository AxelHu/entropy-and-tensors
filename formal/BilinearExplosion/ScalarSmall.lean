import BilinearExplosion.ScalarEnd

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

lemma fine_end (hl : 4 ≤ l) (hd : d ≤ H) : fine l d H ≤ 1-H*(l+3)/(2*l) := by
  have hu : 0 < l := by linarith
  unfold fine
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (by nlinarith : 0 ≤ l^2-3*l-2)]

lemma fine_four (hh : H^2+2*H=4) (hh₀ : 0 ≤ H) (hd : d ≤ H) : fine 4 d H ≤ 0 := by
  have hx : 6/5 ≤ H := by by_contra! h; nlinarith
  exact (fine_end le_rfl hd).trans (by linarith)

lemma fine_five (hl : 5 ≤ l) (hh : H^2+2*H=l) (hh₀ : 0 ≤ H) (hd : d ≤ H) :
    fine l d H ≤ -1/7 := by
  have hx : 10/7 ≤ H := by by_contra! h; nlinarith
  refine (fine_end (by linarith : 4 ≤ l) hd).trans ?_
  have hu : 0 < l := by linarith
  field_simp
  rw [←hh]
  nlinarith only [mul_nonneg hh₀ (by nlinarith : 0 ≤ 7*H^2-2*H-11)]

variable (p : Shape l β d s g h x y)
include p

lemma Shape.csmall_win (hl : l = 3) (hb : β = 1) :
    1/36 + cost l g < best l β := by
  have h₀ := p.csmall hl
  rw [hb,best]
  subst l
  linarith

lemma Shape.cfour_win (hl : l = 4) : cost l g < best l β := by
  by_cases hb : β = 1
  · have h₁ := p.cfour hl
    rw [hb,best]
    subst l
    linarith
  have h₀ : g = 0 := p.split.resolve_right (fun he => hb he.1)
  have hh := p.win
  simpa [cost,h₀] using hh

lemma Shape.small_end (hh : H^2+2*H=l) (hh₀ : 0 ≤ H) (hd : d ≤ H) :
    ceiling l d g - (H-d)*lastK l d g < best l β := by
  have he := p.small_cover hd
  rcases p.width with hl|hl|hl
  · have hh₁ : H = 1 := by nlinarith
    by_cases hb : β = 1
    · refine he.trans_lt (lt_of_le_of_lt ?_ (p.csmall_win hl hb))
      subst l H
      unfold fine
      nlinarith [sq_nonneg (d-1/2)]
    have hg : g = 0 := p.split.resolve_right (fun h => hb h.1)
    refine lt_of_eq_of_lt ?_ p.win
    rw [hl,hh₁,hg,lastK,if_pos rfl,ceiling,cost]
    ring
  · apply he.trans_lt
    have hf := fine_four (by linarith) hh₀ hd
    have h₁ := p.cfour_win hl
    rw [←hl] at hf
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos p.nonneg hf,h₁]
  apply he.trans_lt
  nlinarith only [p.win,p.cd hl,mul_le_mul_of_nonneg_left (fine_five hl hh hh₀ hd) p.nonneg]

end BilinearExplosion.Peak
end

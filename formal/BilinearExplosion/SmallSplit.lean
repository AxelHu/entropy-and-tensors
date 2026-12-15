import BilinearExplosion.DualMixed

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

lemma single3 (hs : 1 ≤ s) (ht : s = x+2*y) (hg : g = x-y)
    (ho : 0 ≤ g) (hc : 1 ≤ 12*(1-x)*(x-2*g)) (hu : x ≤ 1) :
    x*g - 2*y*(s-1) ≤ 35/512 := by
  have hx : 1/3 ≤ x := by linarith
  have hp : 0 < x-2*g :=
    pos_of_mul_pos_right (by linarith : 0 < 12*(1-x)*(x-2*g)) (by linarith)
  have hj : 1/8 ≤ x-2*g := by
    nlinarith only [hc,mul_nonneg (sub_nonneg.mpr hx) hp.le]
  let r := s/4-3/32
  have h₁ : g ≤ r := by unfold r; linarith
  have h₂ : x ≤ (s+2*r)/3 := by linarith
  have h₃ : (s-r)/3 ≤ y := by linarith
  have hz : (s+2*r)/3*r - 2*((s-r)/3)*(s-1) ≤ 35/512 := by
    unfold r
    nlinarith [sq_nonneg (s-1)]
  nlinarith only [hz,mul_le_mul h₂ h₁ ho (by linarith),mul_le_mul_of_nonneg_right h₃
    (sub_nonneg.mpr hs)]

lemma double3 (hs : 1 ≤ s) (ht : s = 2*x+y) (hg : g = x-y)
    (ho : 0 ≤ g) (hc : 1 ≤ 12*y*(1-y-2*g)) (hy : 0 ≤ y) :
    x*g - y*(s-1) ≤ 2/25 := by
  let r := s/4-1/20
  have hp : 0 < 1-y-2*g :=
    pos_of_mul_pos_right (by linarith : 0 < 12*y*(1-y-2*g)) (by linarith)
  have h₁ : g ≤ r := by
    by_contra! H
    have h₂ : y ≤ (s-2*r)/3 := by linarith
    have h₃ : 1-y-2*g ≤ (3-s-4*r)/3 := by linarith
    have hh : 12*((s-2*r)/3)*((3-s-4*r)/3) ≤ 24/25 := by
      unfold r
      nlinarith [sq_nonneg (s-1)]
    nlinarith only [hh,hc,mul_le_mul h₂ h₃ hp.le (by linarith)]
  have h₂ : x ≤ (s+r)/3 := by linarith
  have h₃ : (s-2*r)/3 ≤ y := by linarith
  have hz : (s+r)/3*r - ((s-2*r)/3)*(s-1) ≤ 2/25 := by
    unfold r
    nlinarith [sq_nonneg (s-1)]
  nlinarith only [hz,mul_le_mul h₂ h₁ ho (by linarith),mul_le_mul_of_nonneg_right h₃
    (sub_nonneg.mpr hs)]

variable (p : Shape l 1 d s g h x y)
include p

lemma Shape.mix_three (hl : l = 3) (hg : g ≠ 0) :
    h*x*splitCredit l d g h - 2*(l-h)*y*(s-1) < 2*best l 1 := by
  obtain ⟨_,h₁,h₂⟩ := p.split.resolve_left hg
  subst l
  have ht := p.total
  unfold splitCredit margin best
  rcases p.mult with hh|hh
  · have hu := single3 p.enough (by rw [hh] at ht; linarith) p.gap p.order
      (by linarith [h₁ hh]) p.upper
    rw [hh]
    nlinarith
  have hu := double3 p.enough (by rw [hh] at ht; linarith) p.gap p.order
    (by linarith [h₂ hh]) p.lower
  rw [hh]
  nlinarith

end BilinearExplosion.Peak
end

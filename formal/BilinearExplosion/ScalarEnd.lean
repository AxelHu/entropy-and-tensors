import BilinearExplosion.Penalty

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

def ceiling (l d g : ℝ) := d-(l+3)*d^2/(2*l)+cost l g

def fine (l d H : ℝ) := 1-H + (l-3)*d/(2*l)+(H-d)/l^2

def lastK (l d g : ℝ) := if g=0 then d else (1-1/l^2)*d

lemma ordinal (hl : 3 ≤ l) (he : β ≤ 1) (h₁ : F ≤ cap l d g) :
    base l β d + (2*l-2*β-1)*F ≤ base l β d + (2*l-2*β-1)*cap l d g := by
  exact add_le_add_right (mul_le_mul_of_nonneg_left h₁ (by linarith)) _

variable (p : Shape l β d s g h x y)
include p

lemma Shape.end_cost : base l β d + (2*l-2*β-1)*cap l d g ≤ ceiling l d g := by
  have hl : 0 < l := by linarith [p.large]
  by_cases hb : β = 1
  · rw [hb]
    unfold base cap ceiling cost
    exact le_of_eq (by field_simp; ring)
  have hg : g = 0 := p.split.resolve_right (fun he => hb he.1)
  have hd : 0 ≤ l-d := by linarith [p.mass,p.enough,p.b0]
  rw [hg]
  unfold base cap ceiling cost
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr p.b1) (mul_nonneg p.nonneg hd)]

lemma Shape.last_k : (d+1-y)*lastK l d g ≤ 2*cap l d g := by
  have hl := p.large
  have hh : 0 < l := by linarith
  by_cases hg : g = 0
  · rw [lastK,if_pos hg,hg,cap]
    exact le_of_eq (by
      field_simp
      linear_combination d*p.equal_width hg)
  rw [lastK,if_neg hg,cap]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right p.simple_width
    (mul_nonneg (by linarith : 0 ≤ l+1) p.nonneg),
    mul_nonneg (mul_nonneg hh.le (by linarith : 0 ≤ l-1)) (sq_nonneg g)]

lemma Shape.small_cover (hd : d ≤ H) :
    ceiling l d g - (H-d)*lastK l d g ≤ d*fine l d H + cost l g := by
  have hl : 0 < l := by linarith [p.large]
  rw [ceiling,lastK,fine]
  split
  · field_simp
    nlinarith only [mul_nonneg p.nonneg (sub_nonneg.mpr hd)]
  exact le_of_eq (by field_simp; ring)

lemma Shape.low_width (hd : d = 0) : cap l d g = 0 := by
  have hg : g = 0 := by
    nlinarith only [hd,p.gd,p.order,mul_le_mul_of_nonneg_right p.large p.order]
  simp [cap,hg,hd]

end BilinearExplosion.Peak
end

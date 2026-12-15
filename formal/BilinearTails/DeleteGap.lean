import BilinearTails.Curve

noncomputable section
namespace BilinearTails.Window

variable {l β d s F b k K f x z p φ u w h : ℝ}


theorem deleted (hl : 5 ≤ l) (hd : 0 ≤ d) (hβ : β ≤ 1)
    (hu : (l+1-β)*d ≤ β) : 0 < gap (l-1) (β-1) d := by
  have g : 0 < l-1 := by linarith
  have hg : 0 < l := by linarith
  have h : l*d ≤ β := by nlinarith only [hu,mul_nonneg (by linarith : 0 ≤ 1-β) hd]
  have h₁ := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 5*l-4*β-3)
  have h₂ := mul_nonneg (by linarith : 0 ≤ 1-β) (by linarith : 0 ≤ 5*l-4*β-7)
  have h₃ := mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ 2*l-1)
  unfold gap
  field_simp
  linarith

lemma deleted_seven (hu : (4+1-(1/2:ℝ))*d ≤ 1/2) :
    0 < gap 3 (1/2-1) d := by unfold gap;linarith

lemma six (h : 3/13 ≤ d) (hu : d ≤ 1/4) (hk : k ≤ 2*d) :
    fval 3 0 d - gap 3 0 d * k < -(1/16) := by
  have hx := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)
  have hy := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h)
  unfold fval gap
  linarith

/-- Three sites inside the four-site problem at m=4. -/
lemma four (h : 1/6 < d) (hu : d < 1/3) :
    fval 2 0 d - u*(1-6*d+u) < -(1/12) := by
  have hx := mul_pos (sub_pos.mpr hu) (sub_pos.mpr h)
  have hy := sq_nonneg (u - 3*(d-1/6))
  unfold fval
  linarith

/-- The forced-null triple bound at m=3. -/
lemma three :
    fval 2 (1/2) d - u*(1-5*d+u) =
      fval 2 (1/2) (d-u) - u*(1/2-3*u/2) := by
  unfold fval
  ring

lemma near_free_gap (hl : 2 ≤ l)
    (h : (l = 2 ∧ β = 1/2) ∨ (3 ≤ l ∧ β ≤ 1))
    :
    (2*l-2*β-1)*β/(l+1) + 1 - (l-β) < 0 := by
  have : 0 < l+1 := by linarith
  field_simp
  rcases h with ⟨rfl,rfl⟩|⟨g,b⟩
  · norm_num
  have e := mul_nonneg (sub_nonneg.mpr g) (by linarith : 0 ≤ l-1)
  have f := mul_nonneg (sub_nonneg.mpr b) (by linarith : 0 ≤ 3*l-2-2*β)
  linarith


end BilinearTails.Window
end

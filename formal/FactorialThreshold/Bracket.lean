import FactorialThreshold.Series

noncomputable section
namespace FactorialThreshold
open scoped Classical
variable {x w e b : ℝ} {h : ℕ}


def topMass (x w : ℝ) (h : ℕ) := 1 + terms x h - (h+1)*w^h

lemma bracket_estimates (hh : 2 ≤ h) (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1) :
    let S := topMass x w h
    S ≤ h+1 ∧
    (h*(1-w) ≤ 1 → h*(1-w) ≤ S) ∧
    (1 ≤ h*(1-w) → x*(h*(1-w)-1) ≤ (h-1:ℝ)*(S-1)) := by
  cases h with
  | zero => omega
  | succ j =>
    have hj : 0 < j := by omega
    have hx0 := hw.trans hwx
    have h1 := terms_ge hw hwx hx j
    have h2 := pow_le_pow_left₀ hw hwx (j+1)
    have h3 := pow_le_one₀ hw (hwx.trans hx) (n := j)
    have h4 := terms_first hx0 hj
    have h5 := terms_le hx0 hx (j+1)
    dsimp only [topMass]
    rw [terms,Nat.cast_succ]
    rw [terms,Nat.cast_succ] at h5
    rw [pow_succ w j] at h2 ⊢
    refine ⟨?_,?_,?_⟩
    · nlinarith only [h5,show 0 ≤ (j+1+1:ℝ)*(w^j*w) by positivity]
    · intro ha
      have e := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h3)
      nlinarith only [h1,h2,e]
    intro ha
    have a := mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr ha)
    have c := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ (j+1:ℝ)*w by positivity)
    have f := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j : (0:ℝ) ≤ j)
    nlinarith only [a,c,f]


end FactorialThreshold
end

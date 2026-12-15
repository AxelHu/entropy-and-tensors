import GraphMenus.TrimPair

/-! Absorbing the cost of clipping and paying for uniform mixing. -/
namespace GraphMenus.Trim

theorem reserve {v W k A Z u : ℝ} (hk : 3 ≤ k)
    (hA : A = k*u) (hv : v*W = A) (hZ : Z = u*W-k)
    {c : ℝ} (hc : c^2=2-2/k) :
    A^2+v*k*(k-2)=c^2*A^2-v*(k-2)*Z := by
  have hh : c^2*k=2*k-2 := by rw [hc]; field_simp
  rw [hZ,hA]
  rw [hA] at hv
  linear_combination (-k*u^2)*hh + ((k-2)*u)*hv

theorem cap_square {v W k A Z u c Q E F : ℝ} (hk : 3 ≤ k)
    (hA : A = k*u) (hv : v*W = A) (hZ : Z = u*W-k)
    (hc : c^2=2-2/k) (h1 : k ≤ A) (h2 : A ≤ 101/100*k)
    (h3 : 9000*(A-k) ≤ Z) (h4 : 1/100 ≤ v) (h5 : v ≤ 2)
    (hq : 0 ≤ Q) (he : 0 ≤ E)
    (hs : F^2 ≤ A^2+v*(k*(k-2)+80000*E+k*Z/8-Q/16)) :
    F^2 ≤ c^2*k^2-Q/2000+160000*E := by
  have hr := reserve hk hA hv hZ hc
  have h6 : c^2 ≤ 2 := by rw [hc]; exact sub_le_self _ (by positivity)
  have z : 0 ≤ Z := by linarith
  have e : 0 ≤ A-k := by linarith
  have g : 0 ≤ 7/8*k-2 := by linarith
  have hg : k/500 ≤ v*(7/8*k-2) := by
    linarith only [hk,mul_le_mul_of_nonneg_right h4 g]
  have hh : c^2*A^2-c^2*k^2 ≤ k/500*Z := by
    have ha : A^2-k^2 ≤ 3*k*(A-k) := by
      nlinarith only [mul_le_mul_of_nonneg_right (show A+k ≤ 3*k by linarith) e]
    nlinarith only [ha,mul_le_mul_of_nonneg_right h6 (show 0 ≤ A^2-k^2 by nlinarith),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ k by linarith),
      mul_nonneg (show 0 ≤ k by linarith) e]
  linarith only [hr,hs,hh,mul_le_mul_of_nonneg_right hg z,
    mul_le_mul_of_nonneg_right h5 he,mul_le_mul_of_nonneg_right h4 hq,hq]

theorem mix {c k Q E F : ℝ} (hk : 3 ≤ k) (hc : 1 ≤ c) (hc' : c^2 ≤ 2)
    (hq : 0 ≤ Q) (he : 0 ≤ E)
    (hs : F^2 ≤ c^2*k^2-Q/2000+160000*E) :
    F ≤ c*((1/100000)*(k+(E-Q)/(k-1))+(1-1/100000)*(k+200000/k*E)) := by
  have h : 0 < 2*c*k := by positivity
  have h1 : 2*c*k*F ≤ 2*c^2*k^2-Q/2000+160000*E := by
    nlinarith only [hs,sq_nonneg (F-c*k)]
  have h2 : (1:ℝ) ≤ c^2 := by nlinarith
  have ht : (2:ℝ) ≤ k-1 := by linarith
  have h3 : k/(k-1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hf : 0 ≤ k/(k-1) := div_nonneg (by linarith) (by linarith)
  have hz : c^2*(k/(k-1)) ≤ 4 := by
    nlinarith only [mul_le_mul hc' h3 hf (by norm_num)]
  refine (mul_le_mul_iff_right₀ h).mp (le_trans h1 ?_)
  have heq : 2*c*k*(c*((1/100000)*(k+(E-Q)/(k-1))+(1-1/100000)*(k+200000/k*E))) =
      2*c^2*k^2+(2/100000)*(c^2*(k/(k-1)))*(E-Q)+(2-2/100000)*200000*c^2*E := by
    have : 0 < k-1 := by linarith
    field_simp
    ring
  rw [heq]
  linarith only [hq,he,mul_le_mul_of_nonneg_right hz hq,
    mul_nonneg (mul_nonneg (sq_nonneg c) hf) he,mul_le_mul_of_nonneg_right h2 he]

end GraphMenus.Trim

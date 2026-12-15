import TangentMedian.Ellipse

/-! Height and endpoint estimates. No requirement that the two anchor
sites realize the diameter until the one-sided estimate. -/
noncomputable section
namespace TangentMedian
open Set
variable {D s t : ℝ} {f : ℝ → ℝ}

lemma Rail.excess (R : Rail D f) :
    f 0 + f D - D ≤ 2 * Real.sqrt (1-D) := by
  let e := (f 0 + f D - D)/2
  by_cases h₀ : 0 ≤ e
  swap
  · unfold e at h₀
    linarith [Real.sqrt_nonneg (1-D)]
  have h₁ : e ≤ 1 := by
    unfold e
    linarith [R.ends.1,R.ends.2,R.len]
  have he : e^2 ≤ 1-D := by
    have ha := R.across e ⟨h₀,h₁⟩
    have hb := mul_le_of_le_one_right (sq_nonneg e) R.ends.1
    have hc : f 0 + f D = 2*e + D := by unfold e;ring
    nlinarith only [ha,hb,congrArg (fun x => e*x) hc]
  linarith only [Real.le_sqrt h₀ (sub_nonneg.mpr R.one) |>.mpr he,
    show f 0 + f D - D = 2*e by unfold e;ring]

lemma Foot.height_sq (F : Foot D f s) (R : Rail D f) : f s ^ 2 ≤ 2*(1-D) := by
  obtain ⟨hl,hl',_⟩ := F.left R
  obtain ⟨hr,hr',_⟩ := F.right R
  have h := R.excess
  have hs := Real.sq_sqrt (sub_nonneg.mpr R.one)
  rcases le_total (f 0 - s) (f D - D + s) with hq | hq
  · have he : (f 0 - D + (D-s))^2 ≤ (Real.sqrt (1-D))^2 := by
      nlinarith only [hl,h,hq]
    linarith
  · have he : (f D - D + s)^2 ≤ (Real.sqrt (1-D))^2 := by
      nlinarith only [hr,h,hq]
    linarith

lemma Foot.height (F : Foot D f s) (R : Rail D f) :
    f s ≤ (3/2) * Real.sqrt (1-D) := by
  nlinarith only [F.height_sq R,R.one,Real.sqrt_nonneg (1-D),
    Real.sq_sqrt (sub_nonneg.mpr R.one)]

/-- At a regular point past the foot, the horizontal coordinate belongs
to [0,t]. For t at least four times the defect the squared transverse
error is only quadratic in that defect. -/
lemma Foot.side_regular (F : Foot D f s) (R : Rail D f) (hD : f D ≤ D)
    (ht : t ∈ Icc 0 D) (hs : s < t) (hl : 4*(1-D) ≤ t) (v : View D f t) :
    f t ^ 2 ≤ t^2 + 4*(1-D)^2 := by
  obtain ⟨u,a,b,hu,ha,hb,ea,eb,hz,h⟩ := v
  have hc : f s ^ 2 ≤ f t ^ 2 := by
    nlinarith only [F.2 t ht,R.nonneg s F.1]
  have h₀ : 0 ≤ u := by
    nlinarith only [h s F.1,hc,sq_nonneg (s-t),hs]
  have hbq : b ≤ f D := by
    nlinarith only [h D R.anchor.2,eb,R.nonneg _ R.anchor.2]
  have hbL : D-t+u ≤ b := by
    nlinarith only [eb,hu,hb]
  have haU : a ≤ t-u+2*(1-D) := by linarith
  have hsq : a^2 ≤ (t-u+2*(1-D))^2 := by nlinarith only [ha,haU]
  have hx : 0 ≤ t-u := by linarith
  nlinarith only [ea,hsq,mul_nonneg hx (show 0 ≤ t+u-4*(1-D) by linarith)]

lemma Foot.one_side (F : Foot D f s) (R : Rail D f) (hD : f D ≤ D)
    (ht : t ∈ Icc 0 D) (hst : s ≤ t) (hl : 4*(1-D) ≤ t)
    {e : ℝ} (he : 0 ≤ e) (herr : 2*(1-D)^2 ≤ t*e) :
    f t ≤ t + e := by
  rcases ht.2.eq_or_lt with h|h
  · rw [h]; linarith
  by_contra! hf
  let v := t+(f t-t-e)/2
  obtain ⟨z,⟨hz,hz'⟩,hv⟩ := R.regular t (min D v) ht.1
    (lt_min h (by unfold v;linarith)) (min_le_left ..)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hz'
  have zmem : z ∈ Icc 0 D := ⟨ht.1.trans hz.le,h₁.le⟩
  have hb := F.side_regular R hD zmem (hst.trans_lt hz) (hl.trans hz.le) hv
  have ha : f z ≤ z+e := by
    nlinarith only [hb,herr,mul_le_mul_of_nonneg_right hz.le he,sq_nonneg e,zmem.1,he]
  have hu := R.swing t ht z zmem
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hz)] at hu
  unfold v at h₂
  linarith

end TangentMedian

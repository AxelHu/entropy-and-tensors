import PlaneDiameter.UpperTaylor
import PlaneDiameter.UpperDistance

/-! Stability of the actual rounded inner and outer circle coordinates in
the integer upper-table check. The rational seeds may be computed without
any real-number oracle. -/

namespace PlaneDiameter.UpperCoordinates

open UpperTaylor UpperDistance

def cosRat (x : ℚ) : ℚ := (cosDigit x : ℚ)/scale
def sinRat (x : ℚ) : ℚ := (sinDigit x : ℚ)/scale
def radiusRat (x : ℚ) : ℚ := snapped (1/(2*cosRat x))
def outputScale : ℕ := 10^14

def innerDigits (x y b : ℚ) : ℤ × ℤ :=
  (snap outputScale (cosRat x-radiusRat b*cosRat y),
     snap outputScale (sinRat x-radiusRat b*sinRat y))

def outerDigits (x b : ℚ) : ℤ × ℤ :=
  (snap outputScale (radiusRat b*cosRat x),
     snap outputScale (radiusRat b*sinRat x))

noncomputable def scaled (p : ℤ × ℤ) : ℂ := UpperDistance.point p / (outputScale:ℂ)

theorem radius_approx (x : ℚ) (a : ℝ)
    (hx : |(snapped x : ℝ)| ≤ 7)
    (ha : |a-(x:ℝ)| ≤ 1/(10:ℝ)^19)
    (hc : (1:ℝ)/2 ≤ Real.cos a) :
    |1/(2*Real.cos a)-(radiusRat x : ℝ)| ≤ 1/(10:ℝ)^17 := by
  let c := Real.cos a
  let u : ℝ := cosRat x
  have hu₀ : |c-u| ≤ (1:ℝ)/(10:ℝ)^18 := by
    have h := (Complex.abs_re_le_norm (circle a-inkUnit x)).trans (unit_approx x a hx ha)
    simpa [c,u,circle,inkUnit,cosRat,Complex.exp_ofReal_mul_I_re,Complex.mul_re] using h
  have hc₀ : 0 < c := by dsimp [c]; linarith
  have hu₁ : (1:ℝ)/4 ≤ u := by linarith [(abs_le.mp hu₀).2]
  have hu₂ : 0 < u := by linarith
  have hfr : 1/(2*c) - 1/(2*u) = (u-c)/(2*c*u) := by
    field_simp
  have hrec : |1/(2*c) - 1/(2*u)| ≤ 4/(10:ℝ)^18 := by
    rw [hfr, abs_div, abs_of_pos (by positivity : 0 < 2*c*u), abs_sub_comm]
    calc
      _ ≤ |c-u| / (1/4:ℝ) := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        exact (show (1:ℝ)/4 ≤ (2*(1/2))*u by linarith).trans
          (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)*(1/2) ≤ 2*c) hu₂.le)
      _ ≤ _ := by linarith
  have hs : |1/(2*u) - (radiusRat x : ℝ)| ≤ 1/(scale:ℝ) := by
    simpa [u,radiusRat,snapped] using
      snap_error scale (by decide) (1/(2*cosRat x))
  exact (abs_sub_le _ (1/(2*u)) _).trans ((add_le_add hrec hs).trans (by norm_num [scale]))

theorem ink_norm_le_two (x : ℚ) (a : ℝ)
    (hx : |(snapped x:ℝ)| ≤ 7) (ha : |a-(x:ℝ)| ≤ 1/(10:ℝ)^19) : ‖inkUnit x‖ ≤ 2 := by
  have h := unit_approx x a hx ha
  rw [norm_sub_rev] at h
  calc
    _ ≤ ‖inkUnit x-circle a‖ + ‖circle a‖ := norm_le_norm_sub_add _ _
    _ ≤ 2 := by
      rw [circle_norm]
      exact (add_le_add h (le_refl (1:ℝ))).trans (by norm_num : (1:ℝ)/(10:ℝ)^18 + 1 ≤ 2)

/-- Controlling the radius and the unit circle independently gives a
uniform bound for every radius-times-angle label. -/
theorem radius_product_approx (b x : ℚ) (β a : ℝ)
    (hb : |(snapped b : ℝ)| ≤ 7) (hbarg : |β-(b:ℝ)| ≤ 1/(10:ℝ)^19)
    (hx : |(snapped x : ℝ)| ≤ 7) (hxarg : |a-(x:ℝ)| ≤ 1/(10:ℝ)^19)
    (hc : 1/2 ≤ Real.cos β) :
    ‖(((1/(2*Real.cos β) : ℝ) : ℂ) * circle a) -
        ((radiusRat b : ℝ) : ℂ) * inkUnit x‖ ≤ 3/(10:ℝ)^17 := by
  let r : ℝ := 1/(2*Real.cos β)
  let w : ℝ := radiusRat b
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by
    dsimp [r]
    exact (div_le_iff₀ (by linarith : 0 < (2:ℝ)*Real.cos β)).2 (by linarith)
  change ‖(r:ℂ)*circle a-(w:ℂ)*inkUnit x‖ ≤ _
  rw [show (r:ℂ)*circle a-(w:ℂ)*inkUnit x =
      (r:ℂ)*(circle a-inkUnit x) + ((r:ℂ)-(w:ℂ))*inkUnit x by ring]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_mul, Complex.norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr₀, Complex.norm_real, Real.norm_eq_abs]
  have hA : r*‖circle a-inkUnit x‖ ≤ 1*(1/(10:ℝ)^18) :=
    mul_le_mul hr₁ (unit_approx x a hx hxarg) (norm_nonneg _) (by norm_num)
  have hB : |r-w| * ‖inkUnit x‖ ≤ (1/(10:ℝ)^17)*2 :=
    mul_le_mul (radius_approx b β hb hbarg hc) (ink_norm_le_two x a hx hxarg)
      (norm_nonneg _) (by positivity)
  exact (add_le_add hA hB).trans (by norm_num)

noncomputable def cart (x y : ℚ) : ℂ := ⟨x,y⟩

private theorem cart_round (x y : ℚ) :
    ‖cart x y - scaled (snap outputScale x, snap outputScale y)‖ ≤
      2/(outputScale:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.sub_im, cart, scaled, UpperDistance.point,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.div_ofReal_im]
  exact (add_le_add (snap_error outputScale (by decide) x)
    (snap_error outputScale (by decide) y)).trans_eq (by ring)

private theorem ink_cart (x : ℚ) : inkUnit x = cart (cosRat x) (sinRat x) := by
  apply Complex.ext <;> simp [cart,cosRat,sinRat,inkUnit,Complex.mul_re,Complex.mul_im]

private theorem cart_outer (b x : ℚ) :
    ((radiusRat b : ℝ) : ℂ) * inkUnit x = cart (radiusRat b*cosRat x) (radiusRat b*sinRat x) := by
  rw [ink_cart]
  apply Complex.ext <;> simp [cart,Complex.mul_re,Complex.mul_im]

private theorem cart_inner (b x y : ℚ) :
    inkUnit x-((radiusRat b : ℝ) : ℂ)*inkUnit y =
      cart (cosRat x-radiusRat b*cosRat y) (sinRat x-radiusRat b*sinRat y) := by
  rw [cart_outer, ink_cart]
  apply Complex.ext <;> simp [cart]

/-- The rounded radial labels used in the upper table have less than
three units of error in the final 10^-14 grid. -/
theorem outer_point_error (b x : ℚ) (β a : ℝ)
    (hb : |(snapped b : ℝ)| ≤ 7) (hbarg : |β-(b:ℝ)| ≤ 1/(10:ℝ)^19)
    (hx : |(snapped x : ℝ)| ≤ 7) (hxarg : |a-(x:ℝ)| ≤ 1/(10:ℝ)^19)
    (hc : 1/2 ≤ Real.cos β) :
    ‖(((1/(2*Real.cos β) : ℝ) : ℂ) * circle a) -
        scaled (outerDigits x b)‖ ≤ 3/(outputScale:ℝ) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (((radiusRat b:ℝ):ℂ)*inkUnit x) _).trans
  have h := radius_product_approx b x β a hb hbarg hx hxarg hc
  have hm : ‖(((radiusRat b:ℝ):ℂ)*inkUnit x) - scaled (outerDigits x b)‖ ≤ 2/(outputScale:ℝ) := by
    rw [cart_outer]
    exact cart_round _ _
  exact (add_le_add h hm).trans (by norm_num [outputScale])

/-- The same bound for translated unit-radius labels. -/
theorem inner_point_error (b x y : ℚ) (β a d : ℝ)
    (hb : |(snapped b : ℝ)| ≤ 7) (hbarg : |β-(b:ℝ)| ≤ 1/(10:ℝ)^19)
    (hx : |(snapped x : ℝ)| ≤ 7) (hxarg : |a-(x:ℝ)| ≤ 1/(10:ℝ)^19)
    (hy : |(snapped y : ℝ)| ≤ 7) (hyarg : |d-(y:ℝ)| ≤ 1/(10:ℝ)^19)
    (hc : 1/2 ≤ Real.cos β) :
    ‖(circle a - (((1/(2*Real.cos β):ℝ):ℂ)*circle d)) -
        scaled (innerDigits x y b)‖ ≤ 3/(outputScale:ℝ) := by
  let t : ℂ := inkUnit x - ((radiusRat b:ℝ):ℂ)*inkUnit y
  apply (norm_sub_le_norm_sub_add_norm_sub _ t _).trans
  have hA : ‖(circle a - (((1/(2*Real.cos β):ℝ):ℂ)*circle d)) - t‖ ≤
      1/(10:ℝ)^18 + 3/(10:ℝ)^17 := by
    rw [show (circle a - (((1/(2*Real.cos β):ℝ):ℂ)*circle d)) - t =
         (circle a-inkUnit x) - ((((1/(2*Real.cos β):ℝ):ℂ)*circle d) - ((radiusRat b:ℝ):ℂ)*inkUnit y) by
         dsimp [t]
         ring]
    exact (norm_sub_le _ _).trans (add_le_add (unit_approx x a hx hxarg)
      (radius_product_approx b y β d hb hbarg hy hyarg hc))
  have hm : ‖t - scaled (innerDigits x y b)‖ ≤ 2/(outputScale:ℝ) := by
    dsimp only [t]
    rw [cart_inner]
    exact cart_round _ _
  exact (add_le_add hA hm).trans (by norm_num [outputScale])

end PlaneDiameter.UpperCoordinates

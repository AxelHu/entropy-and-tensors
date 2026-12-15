import PlanarStar.Circular

/-! The constant and first harmonic of the chord kernel, by three elementary
antiderivatives. This avoids any Fourier series convergence assumptions. -/

noncomputable section
namespace PlanarStar
open Real
set_option maxHeartbeats 900000
def k0 (t x : ℝ) := 2-2*sin (x/2)-t*((2-C)+(2*C/3)*cos x)
def p0 (t x : ℝ) := (2-t*(2-C))*x+4*cos (x/2)-t*(2*C/3)*sin x
def p1 (t x : ℝ) := (2-t*(2-C))*sin x+(8/3)*cos (x/2)^3-4*cos (x/2)-
  (t*C/3)*(x+sin x*cos x)
def p2 (t x : ℝ) := -(2-t*(2-C))*cos x-(8/3)*sin (x/2)^3-(t*C/3)*sin x^2

lemma d0 (t x : ℝ) : HasDerivAt (p0 t) (k0 t x) x := by
  have h := hasDerivAt_id' x
  unfold p0 k0
  convert (((h.const_mul (2-t*(2-C))).add
    ((h.div_const 2).cos.const_mul 4)).sub (h.sin.const_mul (t*(2*C/3)))) using 1
  ring

lemma d1 (t x : ℝ) : HasDerivAt (p1 t) (k0 t x * cos x) x := by
  have h := hasDerivAt_id' x
  have hc := (h.div_const 2).cos
  have hh : cos x = 2 * cos (x/2)^2-1 := by
    simpa only [show 2*(x/2)=x by ring] using cos_two_mul (x/2)
  unfold p1 k0
  convert ((((h.sin.const_mul (2-t*(2-C))).add ((hc.pow 3).const_mul (8/3))).sub
    (hc.const_mul 4)).sub ((h.add (h.sin.mul h.cos)).const_mul (t*C/3))) using 1
  norm_num
  linear_combination 2*sin (x/2)*(-hh) - (t*C/3)*(cos_sq_add_sin_sq x)

lemma d2 (t x : ℝ) : HasDerivAt (p2 t) (k0 t x * sin x) x := by
  have h := hasDerivAt_id' x
  have hs := (h.div_const 2).sin
  have hh : sin x = 2 * sin (x/2) * cos (x/2) := by
    simpa only [show 2*(x/2)=x by ring] using sin_two_mul (x/2)
  unfold p2 k0
  convert (((h.cos.const_mul (-(2-t*(2-C)))).sub
    ((hs.pow 3).const_mul (8/3))).sub ((h.sin.pow 2).const_mul (t*C/3))) using 1
  norm_num
  linear_combination -2*sin (x/2)*hh

lemma first_modes (t a b c : ℝ) :
    (∫ x in (0:ℝ)..2*π, k0 t x * (a + b*cos x + c*sin x)) =
      2*π*(1-t)*((2-C)*a+(C/3)*b) := by
  let p := fun x => a*p0 t x + b*p1 t x + c*p2 t x
  have d (x : ℝ) : HasDerivAt p (k0 t x * (a + b*cos x + c*sin x)) x := by
    unfold p
    convert (((d0 t x).const_mul a).add ((d1 t x).const_mul b)).add
      ((d2 t x).const_mul c) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((by unfold k0; fun_prop : Continuous (fun x => k0 t x * (a + b*cos x + c*sin x))).intervalIntegrable _ _)]
  simp [p,p0,p1,p2,C]
  field_simp
  ring

end PlanarStar

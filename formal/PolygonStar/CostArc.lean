import PolygonStar.Charges
open Real
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 2400000

def correction (T : ℝ) := 9*T^3/(16*(1+T^2))
def tilt (T : ℝ) := 1-T^2+correction T*T-9*T^2/(16*(1+T^2))
def primitive (b x y T p : ℝ) := b*tilt T/2*across x y p+5/8*along x y p*across x y p
def reward (b x y T p : ℝ) := b*correction T*along x y p
def tariff (b x y T : ℝ) := (1+T^2)*b^2-3/2*(x^2+y^2)
def target (b x y : ℝ) := b^2-3/2*(x^2+y^2)
def flat (t c s T b X Y : ℝ) := t*(b+c*X)^2-2/(1+t^2)*s*Y^2 -
  b*tilt T*s*X-5/4*s*c*(X^2-Y^2)-2*b*correction T*c*X

lemma flat_expand (b x y p q T : ℝ) :
    2*charge b x y p q (testAt b x y)
    - (primitive b x y T p - primitive b x y T q)
    - (reward b x y T p + reward b x y T q) =
    flat (tan (turn p q)) (cos (2*turn p q)) (sin (2*turn p q)) T b
      (along x y (half p q)) (across x y (half p q)) := by
  simp only [charge,Aterm,Bterm,primitive,reward,testAt,flat,
    (left_end x y p q).1,(left_end x y p q).2,(right_end x y p q).1,(right_end x y p q).2]
  ring

lemma cross_eq (t T : ℝ) :
    cross t T = t*((1-t^2)/(1+t^2)) - tilt T*t/(1+t^2) - correction T*((1-t^2)/(1+t^2)) := by
  unfold cross tilt correction
  field_simp
  ring

lemma flat_tan (t T b X Y w : ℝ) :
    flat t ((1-t^2)/(1+t^2)) (2*t/(1+t^2)) T b X Y =
    form t T w b X Y + T*target b X Y + w*tariff b X Y T := by
  unfold flat form diag₀ diag₁ diag₂ target tariff
  rw [cross_eq]
  field_simp
  ring

theorem arc_lower {p q a : ℝ} (hp : p ≤ q) (hg : q-p ≤ π)
    (ha : 0 < a) (ha' : a < π/4) (b x y : ℝ) :
    (tan a)*target b x y + (turn p q-a)*tariff b x y (tan a) +
      (primitive b x y (tan a) p - primitive b x y (tan a) q) +
      (reward b x y (tan a) p + reward b x y (tan a) q) ≤
      2*charge b x y p q (testAt b x y) := by
  have hl : 0 ≤ turn p q := by unfold turn; linarith
  have hu : turn p q ≤ π/4 := by unfold turn; linarith
  obtain ⟨hc,ht,ht',het⟩ := acute hl hu
  have hT := tan_pos_of_pos_of_lt_pi_div_two ha (by linarith)
  have hT' : tan a < 1 := by
    rw [← tan_pi_div_four]
    exact tan_lt_tan_of_nonneg_of_lt_pi_div_two ha.le (by linarith) ha'
  have hf := Margins.closed ht ht' hT hT' b (along x y (half p q)) (across x y (half p q))
  rw [het,(acute ha.le ha'.le).2.2.2] at hf
  have h := flat_expand b x y p q (tan a)
  rw [(doubles hc).1,(doubles hc).2,flat_tan (w:=turn p q-a)] at h
  unfold tariff target at h ⊢
  rw [frame] at h
  linarith only [h,hf]
end PolygonStar

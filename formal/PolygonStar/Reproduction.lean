import PolygonStar.Charges
open Real PlanarStar
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 1200000

def endpoint (b x y w p : ℝ) := cos ((p-w)/2)*testAt b x y p

lemma oriented_charge (b x y p q w : ℝ)
    (hc : 0 < cos (turn p q)) :
    2*charge b x y p q (fun t => 2*sin ((t-w)/2)) =
    endpoint b x y w p - endpoint b x y w q := by
  let a := turn p q
  let h := (half p q-w)/2
  have hl : (p-w)/2=h-a := by unfold a h turn half;ring
  have hr : (q-w)/2=h+a := by unfold a h turn half;ring
  have hu : 2/(1+tan a^2)=2*cos a^2 := by
    have ha : 0 < cos a := hc
    rw [tan_eq_sin_div_cos,div_eq_iff (by positivity)]
    field_simp
    nlinarith only [cos_sq_add_sin_sq a]
  unfold charge endpoint testAt Aterm Bterm
  dsimp only
  rw [(left_end x y p q).1,(right_end x y p q).1,hu,hl,hr]
  rw [cos_add,cos_sub,sin_add,sin_sub,sin_two_mul,tan_eq_sin_div_cos]
  unfold a
  field_simp
  ring

lemma reproduce (b x y p q w : ℝ)
    (hp : p ≤ q) (hg : q-p ≤ π) (hr : q ≤ w+2*π)
    (hw : w ≤ p) :
    2*charge b x y p q (fun t => chord t w) =
    endpoint b x y w p - endpoint b x y w q := by
  have hc := (acute (a:=turn p q) (by unfold turn;linarith)
    (by unfold turn;linarith)).1
  have h := oriented_charge b x y p q w hc
  unfold charge chord
  dsimp only
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ (p-w)/2) (by linarith)),
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ (q-w)/2) (by linarith))]
  exact h

lemma reproduce' (b x y p q w : ℝ)
    (hp : p ≤ q) (hg : q-p ≤ π) (hl : w-2*π ≤ p)
    (hw : q ≤ w) :
    2*charge b x y p q (fun t => chord t w) =
    -(endpoint b x y w p - endpoint b x y w q) := by
  have hc := (acute (a:=turn p q) (by unfold turn;linarith)
    (by unfold turn;linarith)).1
  have h := oriented_charge b x y p q w hc
  have hn (z : ℝ) (hz : w-2*π ≤ z) (hz' : z ≤ w) : sin ((z-w)/2) ≤ 0 := by
    rw [← neg_sub,neg_div,sin_neg]
    exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  unfold charge at h ⊢
  unfold chord
  dsimp only at h ⊢
  rw [abs_of_nonpos (hn p hl (by linarith)),abs_of_nonpos (hn q (by linarith) hw)]
  linarith only [h]
end PolygonStar

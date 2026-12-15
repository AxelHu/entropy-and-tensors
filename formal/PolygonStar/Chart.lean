import PolygonStar.MarginCheck
import PolygonStar.Literals
import PolygonStar.ArcForm
noncomputable section
namespace PolygonStar
open PlanarStar
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def approx (k : Bool) (x : ℝ) :=
  if k then x*(256*x^6+3171*x^4+4970*x^2+1155)/(925*x^6+4725*x^4+5355*x^2+1155)
  else x*(31*x^2+15)/(9*x^4+36*x^2+15)

namespace Margins

lemma real_sq (p : Site) (q : Poly) : (Poly.sq q).real p = (q.real p)^2 := by
  rw [pow_two]; rfl
lemma real_cb (p : Site) (q : Poly) : (Poly.cb q).real p = (q.real p)^3 := by
  rw [pow_succ,pow_two]; rfl

private lemma den_pos (v : Bool) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < value (den v) x y := by
  cases v <;> simp [value,den,real_sq,r,a,b,site] <;> positivity

private lemma fraction (v k : Bool) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < value (V v k) x y ∧
    value (W v k) x y / value (V v k) x y =
      approx k (value (diff v) x y / value (den v) x y) := by
  have hd := den_pos v hx hy
  unfold value at hd ⊢
  cases k <;> simp [V,W,P,Q,approx,real_sq,real_cb] <;> constructor
  all_goals first | positivity | field_simp

lemma on_chart (v k : Bool) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (z U T : ℝ) :
    0 ≤ form (value (a v) x y / value r x y) (value (b v) x y / value r x y)
      (approx k (value (diff v) x y / value (den v) x y)) z U T := by
  have hr : 0 < value r x y := by
    simp [value,r,site]
    positivity
  obtain ⟨hv,hw⟩ := fraction v k hx hy
  rw [← hw]
  obtain ⟨hf,_,hj,hd⟩ := accepts v k hx hy
  refine recover _ _ _ _ _ hr hv ?_ ?_ ?_ _ _ _
  · unfold value cutF
    simpa only [value,F,Y,real_sq,Poly.real_mul,Poly.real_sub,Poly.real_add] using hf
  · unfold value cutJ
    simp [value,J,X,real_sq] at hj
    linarith only [hj]
  · unfold value cutF cutG cutR
    simp [value,D,F,G,R,X,Y,real_sq,real_cb] at hd
    linarith only [hd]

end Margins
end PolygonStar

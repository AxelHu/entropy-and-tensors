import PolygonStar.Bracket
noncomputable section
namespace PolygonStar
open Real PlanarStar
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2000
set_option maxRecDepth 4000

lemma interpolate (t T b X Y u v w : ℝ)
    (hu : 0 ≤ form t T u b X Y) (hv : 0 ≤ form t T v b X Y)
    (h : u ≤ w ∧ w ≤ v) : 0 ≤ form t T w b X Y := by
  have he (p q : ℝ) : form t T p b X Y =
      form t T q b X Y + (p-q)*(3/2*(X^2+Y^2)-(1+T^2)*b^2) := by
    unfold form diag₀ diag₁ diag₂
    ring
  rcases le_total 0 (3/2*(X^2+Y^2)-(1+T^2)*b^2) with h1|h1
  · rw [he w u]
    exact add_nonneg hu (mul_nonneg (sub_nonneg.mpr h.1) h1)
  · rw [he w v]
    exact add_nonneg hv (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.2) h1)

namespace Margins

lemma charts (v : Bool) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (t T z U V : ℝ) (ht : value (a v) x y / value r x y = t)
    (hT : value (b v) x y / value r x y = T) (hn : 0 < t) (hm : 0 < T) :
    0 ≤ form t T (arctan t-arctan T) z U V := by
  have hr : 0 < value r x y := by simp [value,r,site]; positivity
  have he : value (diff v) x y / value (den v) x y = (t-T)/(1+t*T) := by
    rw [← ht, ← hT]
    simp only [diff,den,value,real_sq,Poly.real_mul,Poly.real_add,Poly.real_sub]
    unfold value at hr
    field_simp
  have hw (k : Bool) := on_chart v k hx hy z U V
  simp only [he,ht,hT] at hw
  have hs : arctan t-arctan T = arctan ((t-T)/(1+t*T)) := by
    rw [sub_eq_add_neg,← arctan_neg,arctan_add (by nlinarith)]
    rw [mul_neg,sub_neg_eq_add,sub_eq_add_neg]
  rw [hs]
  rcases bracket ((t-T)/(1+t*T)) with h|h
  · exact interpolate _ _ _ _ _ _ _ _ (hw false) (hw true) h
  · exact interpolate _ _ _ _ _ _ _ _ (hw true) (hw false) h

lemma inside {t T : ℝ} (ht : 0 < t) (ht' : t < 1) (hT : 0 < T) (hT' : T < 1)
    (hn : t ≠ T) (z X Y : ℝ) : 0 ≤ form t T (arctan t-arctan T) z X Y := by
  rcases lt_or_gt_of_ne hn with h|h
  · have hp : 0 < 1-T := by linarith
    refine charts true (div_pos ht hp) (div_pos (sub_pos.mpr h) hp) t T z X Y ?_ ?_ ht hT
    all_goals
      simp [value,a,b,r,site]
      field_simp
      ring
  · have hp : 0 < 1-t := by linarith
    refine charts false (div_pos hT hp) (div_pos (sub_pos.mpr h) hp) t T z X Y ?_ ?_ ht hT
    all_goals
      simp [value,a,b,r,site]
      field_simp
      ring

lemma closed {t T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hT : 0 < T) (hT' : T < 1)
    (z X Y : ℝ) : 0 ≤ form t T (arctan t-arctan T) z X Y := by
  let Z := {s : ℝ | 0 ≤ form s T (arctan s-arctan T) z X Y}
  have hc : IsClosed Z := by
    apply isClosed_le continuous_const
    unfold form diag₀ diag₁ diag₂ cross
    fun_prop (disch := intros; positivity)
  change t ∈ Z
  rcases le_total t T with h|h
  · have hi : Set.Ioo 0 T ⊆ Z :=
      fun _ hs => inside hs.1 (hs.2.trans hT') hT hT' hs.2.ne z X Y
    apply closure_minimal hi hc
    rw [closure_Ioo hT.ne]; exact ⟨ht,h⟩
  · have hi : Set.Ioo T 1 ⊆ Z :=
      fun _ hs => inside (hT.trans hs.1) hs.2 hT hT' hs.1.ne' z X Y
    apply closure_minimal hi hc
    rw [closure_Ioo hT'.ne]; exact ⟨h,ht'⟩

end Margins
end PolygonStar

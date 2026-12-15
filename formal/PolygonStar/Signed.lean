import PolygonStar.Measure
import PolygonStar.Constant
import PlanarStar.Order

/-! Sharp constant and first harmonic simultaneously, for *signed*
charges on the support of any balanced n-tuple. -/
open Real PlanarStar Finset
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 1800000

private lemma dual (b c m X Y R L : ℝ) (hc : 0 < c)
    (h : L ≤ 2*(m*b+(-2*c/3*X)*X+(-2*c/3*Y)*Y)-R)
    (hr : 2/c*target b (-2*c/3*X) (-2*c/3*Y) ≤ 2*R) :
    L ≤ c*m^2 - 2*c/3*(X^2+Y^2) := by
  unfold target at hr
  field_simp at hr
  refine le_of_mul_le_mul_left ?_ hc
  nlinarith only [sq_nonneg (b-c*m),mul_le_mul_of_nonneg_left h hc.le,hr]

variable {ι : Type*} [Fintype ι]

private lemma characters (u p : ι → ℝ) (b x y : ℝ) :
    (∑ i, p i*testAt b x y (u i)) =
    (∑ i, p i)*b + x*(∑ i, p i*cos (u i)) + y*(∑ i, p i*sin (u i)) := by
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold testAt along;ring

lemma Tour.major {n : ℕ} (g : Tour n) (hn : 3 ≤ n) (p : Fin n → ℝ) :
    gram chord g.angles p ≤ sharp n*(∑ i,p i)^2 -
    2*sharp n/3*((∑ i,p i*cos (g.angles i))^2 + (∑ i,p i*sin (g.angles i))^2) := by
  let x := -2*sharp n/3*(∑ i,p i*cos (g.angles i))
  let y := -2*sharp n/3*(∑ i,p i*sin (g.angles i))
  obtain ⟨ha,hb⟩ := phase_bounds hn
  obtain ⟨b,q,hq,he,hr⟩ := g.exist_charges ha hb (scale g.pos) x y (∑ i,p i)
  have h := compare g.angles p q (fun t => testAt b x y (g.angles t)) hq he
  rw [characters] at h
  rw [show (n:ℝ)*tan (phase n)=2/sharp n by unfold sharp;field_simp] at hr
  exact dual _ _ _ _ _ _ _ (sharp_pos hn) h hr

theorem signed_chord {n : ℕ} (hc : Fintype.card ι = n) (hn : 3 ≤ n)
    (u p : ι → ℝ) (hx : ∑ i, cos (u i) = 0) (hy : ∑ i, sin (u i) = 0) :
    gram chord u p ≤ sharp n*(∑ i,p i)^2 -
    2*sharp n/3*((∑ i,p i*cos (u i))^2 + (∑ i,p i*sin (u i))^2) := by
  obtain ⟨g,e,he⟩ := order hc (by omega) u hx hy
  have hl (i j) : chord (g.angles i) (g.angles j) = chord (u (e i)) (u (e j)) :=
    chord_rep (he i).1 (he i).2 (he j).1 (he j).2
  have ha := g.major hn (fun i => p (e i))
  unfold gram at ha ⊢
  simp only [hl] at ha
  simp only [Tour.angles,fun i => (he i).1,fun i => (he i).2] at ha
  simp_rw [Equiv.sum_comp e (fun i => p i*cos (u i)),Equiv.sum_comp e (fun i => p i*sin (u i)),
    Equiv.sum_comp e p] at ha
  have hw (i : ι) := Equiv.sum_comp e (fun j => p i*p j*chord (u i) (u j))
  simp_rw [hw,Equiv.sum_comp e (fun i => ∑ j, p i*p j*chord (u i) (u j))] at ha
  exact ha

theorem signed_kernel {n : ℕ} (hc : Fintype.card ι = n) (hn : 3 ≤ n)
    (u p : ι → ℝ) (hx : ∑ i, cos (u i) = 0) (hy : ∑ i, sin (u i) = 0) :
    gap n*((∑ i,p i)^2 - 2/3*((∑ i,p i*cos (u i))^2 + (∑ i,p i*sin (u i))^2)) ≤
    gram K u p := by
  have h := signed_chord hc hn u p hx hy
  have he (i j : ι) : p i*p j*K (u i) (u j) =
      C*(p i*p j)-p i*p j*chord (u i) (u j)-
      (2*C/3)*((p i*cos (u i))*(p j*cos (u j))+(p i*sin (u i))*(p j*sin (u j))) := by
    rw [K,cos_sub];ring
  unfold gram at h ⊢
  simp only [he,sum_sub_distrib,← mul_sum,sum_add_distrib,← sum_mul]
  unfold gap
  linarith only [h]

end PolygonStar

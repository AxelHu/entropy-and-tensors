import PolygonStar.ContactCheck
import PolygonStar.Sylvester
namespace PolygonStar.Contact
open PlanarStar
set_option maxHeartbeats 1500000

private lemma body_symm (i j : ℕ) (hi : i < 5) (hj : j < 5) : body i j = body j i := by
  interval_cases i <;> interval_cases j <;> rfl

private lemma diag_symm (i j : ℕ) (x : ℕ → Poly) (p : Site) :
    (diag i j x).real p = (diag j i x).real p := by
  simp only [diag,Poly.real_mul,mul_comm]

private lemma bil_symm (i j : ℕ) (x y : ℕ → Poly) (p : Site) :
    (bil i j x y).real p = (bil j i x y).real p := by
  simp only [bil,Poly.real_mul,Poly.real_add,add_comm]

private lemma symmetric (p : Site) (i : ℕ) (hi : i < 5) (j : ℕ) (hj : j < 5) :
    (coeff i j).real p = (coeff j i).real p := by
  simp only [coeff,boost,body_symm i j hi hj,Poly.real_add,Poly.real_sub,Poly.real_mul,
    diag_symm i j,bil_symm i j]

theorem nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a : Fin 5 → ℝ) :
    0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, value (coeff i j) x y * a i * a j :=
  Sylvester.nonneg (fun i j => value (coeff i j) x y)
    (symmetric (site x y)) (leading hx hy) a
end PolygonStar.Contact

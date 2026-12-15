import PolygonStar

/-! Standalone interfaces in mathlib notation. The proof library does not import this file. -/
open Real Finset Module
namespace PolygonComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

theorem fixed_n (hd : finrank ℝ E = 2) (hn : 2 ≤ n) (c : ℝ) :
    (∀ x : Fin n → E, Function.Injective x → ∀ y : E,
      ∃ i, ∑ j, dist (x j) (x i) ≤ c * ∑ j, dist (x j) y) ↔
    2/(n:ℝ)*cot (π/(2*n)) ≤ c := by
  exact PolygonStar.optimal hd hn c

theorem with_repetitions (hd : finrank ℝ E = 2) (hn : 2 ≤ n) (x : Fin n → E) (y : E) :
    ∃ i, ∑ j, dist (x j) (x i) ≤ (2/(n:ℝ)*cot (π/(2*n))) * ∑ j, dist (x j) y := by
  rw [← PolygonStar.cot_value (show 0 < n by omega)]
  exact PolygonStar.finite_all hd hn x y

theorem equality_iff (hd : finrank ℝ E = 2) (hn : 3 ≤ n) (x : Fin n → E) (y : E)
    (hp : 0 < ∑ j, dist (x j) y) :
    (∀ i, 2/(n:ℝ)*cot (π/(2*n)) * ∑ j, dist (x j) y ≤ ∑ j, dist (x j) (x i)) ↔
    ∃ r : ℝ, 0 < r ∧ ∃ e : Fin n ≃ Fin n,
      (∀ i,dist (x (e i)) y = r) ∧
      ∀ i j,dist (x (e i)) (x (e j)) =
        2*r*|sin (((i.val:ℝ)-j.val)*π/n)| := by
  exact PolygonStar.rigidity hd hn x y hp

theorem signed_chords (hn : 3 ≤ n) (u p : Fin n → ℝ)
    (hx : ∑ i, cos (u i) = 0) (hy : ∑ i, sin (u i) = 0) :
    ∑ i, ∑ j, p i*p j*(2*|sin ((u i-u j)/2)|) ≤
      (2/(n:ℝ)*cot (π/(2*n))) * (∑ i,p i)^2 -
      2*(2/(n:ℝ)*cot (π/(2*n)))/3*((∑ i,p i*cos (u i))^2 + (∑ i,p i*sin (u i))^2) := by
  rw [← PolygonStar.cot_value (show 0 < n by omega)]
  exact PolygonStar.signed_chord (Fintype.card_fin n) hn u p hx hy

#print axioms fixed_n
#print axioms with_repetitions
#print axioms equality_iff
#print axioms signed_chords
end PolygonComparison

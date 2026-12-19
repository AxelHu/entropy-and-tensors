import Staircase

namespace StaircaseCriticalEstimateTests
open Staircase.CriticalEstimates

theorem lower_upper_norm {b r a e d ε t K : ℝ}
    (bp : 0<b) (br : b<r) (ep : 0≤ε) (t0 : 0≤t) (t1 : t≤1)
    (small : 3*ε≤(r-b)/2) (shear : K^2*ε≤(r-b)/2)
    (alo : b+ε*t≤a) (ahi : a≤b+3*ε) (dd : d=r-ε*t)
    (ee : e^2≤K^2*ε^2*t) (x y : ℝ) :
    b^2*(x^2+y^2)≤(a*x+e*y)^2+(d*y)^2 ∧
      (a*x+e*y)^2+(d*y)^2≤r^2*(x^2+y^2) :=
  calibrated_triangular bp br ep t0 t1 small shear alo ahi dd ee x y

/-- With a common geometric bound on the recurrence coefficients,
the iteration error and adjacent-shelf separation are uniform. -/
theorem resonant_gap {P : Type*} (s v : P → ℕ → ℝ) {b c C η M : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hC : 0 ≤ C) (hη : 0 ≤ η) (hη' : η < 1)
    (hM : 0 ≤ M) (hc : 0 < c) (hs : ∀ p n, 0 ≤ s p n)
    (bound : ∀ p n, s p n ≤ C * η^n) (init : ∀ p, 0 ≤ v p 0 ∧ v p 0 ≤ M)
    (step : ∀ p n, v p (n+1) = (1 + s p n) * v p n + c) :
    ∃ D k : ℝ, 0 ≤ D ∧ 0 < k ∧
      (∀ p n, |v p n - c*n| ≤ D) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ p q, k*n*b^n ≤ b^n*v p n - b^(n+1)*v q (n+1) :=
  uniform_adjacent_gap s v hb hb' hC hη hη' hM hc hs bound init step

end StaircaseCriticalEstimateTests

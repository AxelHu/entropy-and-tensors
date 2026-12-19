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

end StaircaseCriticalEstimateTests

import ArithmeticCloud.Cap
import ArithmeticCloud.Lifting

/-! Public entry points. The geometry outside the finite pair counts and packet selection is in the paper. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


theorem simultaneous (n : ℕ) (hn : 4 ≤ n) :
    2^(2*n) ≤ n*(balanced (2*n)).card ∧
    ∀ (r B : ℕ), 0 < r →
      ((closeAxis (balanced (2*n)) (2*n) r B).card+(closeAngle (balanced (2*n)) (2*n) r B).card)*r ≤
        8064*Binary.cost (2*n)*(r*2^(2*n)+B*4^(2*n)) :=
  ⟨balanced_lower n hn, fun r B hr => sample_bound (balanced_len (2*n)) r B hr⟩

end ArithmeticCloud

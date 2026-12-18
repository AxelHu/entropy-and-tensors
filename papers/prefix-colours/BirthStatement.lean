import PrefixColours

open Finset Filter
open scoped Topology

namespace PrefixColourTests

/-- The two conclusions of the paper's optimal-prefix stability
proposition, including the o(N²) count of badly placed entries. -/
theorem stability {J : Type*} [DecidableEq J] (C : ℕ×ℕ→J)
    (proper : PrefixColours.separate C) {c : ℝ} (hc : 0≤c)
    (cap : ∀ n,((PrefixColours.symbols C n).card:ℝ)≤Real.sqrt 2*n+c) :
    Tendsto (fun n => ((PrefixColours.symbols C n).card:ℝ)/n) atTop (𝓝 (Real.sqrt 2)) ∧
    ∀ ε : ℝ, 0<ε → ε<1/10 → ∀ η : ℝ, 0<η →
      ∃ R,∀ N≥R,(((PrefixColours.square N).filter (PrefixColours.PriceSlack.bad C ε)).card:ℝ)
        ≤η*(N:ℝ)^2 :=
  ⟨PrefixColours.Stability.stability_ratio proper hc cap,
    fun _ ep el η hp => PrefixColours.PriceSlack.birth_stability proper hc cap ep el η hp⟩

end PrefixColourTests

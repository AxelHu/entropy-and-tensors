import ToleranceClocks.Helly
import ToleranceClocks.Build

/-! The generic convex program is an interval clock on the full Boolean lattice. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

namespace Basin
variable {p : Basin V E} {r : V → ℝ} {S T : Finset V} {x : E}

theorem present [Fintype V] [FiniteDimensional ℝ E] {K : Family V}
    (h : FitsSets p K) : Presented K (Module.finrank ℝ E) := by
  obtain ⟨r,hr,hc⟩ := p.clean_choice
  have hk : Closed K := by
    intro S T hs ht
    exact (threshold h hr S).mpr (lt_of_le_of_lt (p.mono r hs) ((threshold h hr T).mp ht))
  apply build hk (p.val r) (p.mono r)
  · intro S hs T e
    rwa [threshold h hr,e,← threshold h hr]
  intro S
  obtain ⟨A,B,he⟩ := largest hc S
  obtain ⟨hA,hB⟩ := (he S).mp rfl
  have eq := (he A).mpr ⟨Subset.rfl,hA.trans hB⟩
  have hm (i) (hi : i ∈ A) : p.val r (A.erase i) ≠ p.val r A := by
    intro e
    exact (mem_erase.mp (((he _).mp (e.trans eq)).1 hi)).1 rfl
  obtain ⟨hl,hu⟩ := basis_size h hr hm
  exact ⟨A,B,he,fun hs => hl (hk hA hs),hu⟩

#print axioms present

end Basin

end ToleranceClocks

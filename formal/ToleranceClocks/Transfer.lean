import ToleranceClocks.Budget
import ToleranceClocks.Build
import ToleranceTrees.Tolerance

/-! Tolerance preserves a full interval presentation, with the Erdős–Gallai cost. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {c : Clock V}
  {S : Finset V} {I : Finset ℕ} {K : Family V} {t d : ℕ}

theorem Winners.faces (h : Winners c t S I) (hc : Fits c K d) :
    S ∈ tolerance t K ↔ ∃ i ∈ I, c.lo i ∈ K := by
  rw [mem_tolerance]
  constructor
  · rintro ⟨U,hu,_,ht⟩
    obtain ⟨i,hi,hd⟩ := not_cover h.critical ht
    refine ⟨i,hi,hc.closed ?_ hu⟩
    intro x hx
    exact by_contra fun e =>
      disjoint_left.mp hd (mem_sdiff.mpr ⟨h.1.used hi hx,e⟩) hx
  rintro ⟨i,hi,hk⟩
  obtain ⟨D,hd,e⟩ := h.1 _ hi
  refine ⟨S \ D,hc.stable _ hk _ (e.trans (h.1.rate hi).symm),sdiff_subset,?_⟩
  apply le_trans (card_le_card ?_) hd.1
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact by_contra fun e => hn (mem_sdiff.mpr ⟨hx,e⟩)

theorem transfer (h : Presented K d) (t : ℕ) :
    Presented (tolerance t K) (eta (d+1) (t+1) - 1) := by
  obtain ⟨c,hc⟩ := h
  apply build (hc.closed.tolerance t) (ticket c t) (tickets_monotone c t)
  · intro S hs T e
    rwa [(winner c t T).faces hc,((ticket_eq c t T S).mp e).1,← (winner c t S).faces hc]
  intro S
  have hw := winner c t S
  obtain ⟨hu,hl⟩ := hw.cost hc
  refine ⟨_,_,interval c t S,?_,?_⟩
  · intro hs
    have ht := hl ((hw.faces hc).mp hs)
    omega
  omega

theorem full_collapse (h : Presented K d) (t : ℕ) :
    Collapses (eta (d+1) (t+1) - 1) (tolerance t K) :=
  collapse (transfer h t)

#print axioms transfer
#print axioms full_collapse

end ToleranceClocks

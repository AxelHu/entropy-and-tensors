import ToleranceClocks.Rank
import ToleranceClocks.Lower

/-! Extra labels are paid only for the singleton empty basis. Every other witness is saturated. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {c : Clock V}
  {S : Finset V} {I : Finset ℕ} {K : Family V} {t d : ℕ}

lemma Winners.all_paid (h : Winners c t S I)
    (he : ∀ i ∈ I, (c.lo i).Nonempty) :
    paid c S I = I.biUnion c.lo := by
  apply union_eq_left.mpr
  intro x hx
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
  by_contra h'
  apply hn
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i hi
  obtain ⟨D,hd,e⟩ := h.1 i hi
  exact (c.locate e).2 (mem_sdiff.mpr ⟨hs,fun z =>
    h' (saturation h.critical (he _ hi) hd z)⟩)

lemma Winners.empty_bound (h : Winners c t S I)
    (he : ¬∀ i ∈ I, (c.lo i).Nonempty) :
    #(paid c S I) ≤ t := by
  push Not at he
  obtain ⟨i,hi,hz⟩ := he
  have eq : I = {i} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hi)
    intro j hj
    obtain ⟨D,hd,_⟩ := h.1 j hj
    apply mem_singleton.mpr
    by_contra h'
    obtain ⟨u,hu,_⟩ := hd.2.2 _ hi (Ne.symm h')
    exact not_nonempty_iff_eq_empty.mpr hz ⟨u,hu⟩
  obtain ⟨D,hd,e⟩ := h.1 i hi
  have hp : panel c {i} = c.hi i := by ext; simp [panel]
  rw [eq,paid,singleton_biUnion,hz,empty_union,hp]
  apply le_trans (card_le_card ?_) hd.1
  intro x hx
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
  exact by_contra fun t => hn ((c.locate e).2 (mem_sdiff.mpr ⟨hs,t⟩))

lemma Winners.cost (h : Winners c t S I) (hc : Fits c K d) :
    #(paid c S I) ≤ eta (d+1) (t+1) ∧
    ((∃ i ∈ I, c.lo i ∈ K) → #(paid c S I) < eta (d+1) (t+1)) := by
  by_cases he : ∀ i ∈ I, (c.lo i).Nonempty
  swap
  · have ht := h.empty_bound he
    have hl := eta_lower d t
    omega
  rw [h.all_paid he]
  have hl (i) (hi : i ∈ I) : #(c.lo i) ≤ d+1 := by
    simpa only [h.1.rate hi] using hc.cost (c.lo i)
  have eq : (∃ i ∈ I, c.lo i ∈ K) → ∃ i ∈ I, #(c.lo i) < d+1 := by
    rintro ⟨i,hi,hk⟩
    have hp := hc.cheap _ hk
    rw [h.1.rate hi] at hp
    exact ⟨i,hi,Nat.lt_add_one_of_le hp⟩
  by_cases hs : ∃ i ∈ I, #(c.lo i) < d+1
  · have ht := padded h.critical he hl hs
    exact ⟨Nat.le_of_lt ht,fun _ => ht⟩
  exact ⟨support_le h.critical (fun i hi => (hl i hi).eq_or_lt.resolve_right
    fun e => hs ⟨i,hi,e⟩),fun he => (hs (eq he)).elim⟩

#print axioms Winners.cost

end ToleranceClocks

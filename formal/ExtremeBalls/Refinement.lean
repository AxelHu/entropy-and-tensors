import ExtremeBalls.Generic

/-! Strict comparisons for ordinary radii suffice to retain every genuine optimized drop. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {W E : Type} [Fintype W] [NormedAddCommGroup E]
  {p q : W → E} {k : ℕ} {r : ℝ}

theorem Exact.strict (h : Exact p r k) (hr : 0 < r) : AllExtreme p k := by
  obtain ⟨_,_,ht,he⟩ := h.bound hr
  intro z
  have hb : r ≤ radiusSq p k univ :=
    le_csInf (feasible_nonempty _ _ _) (fun _ hv => h.lower hv)
  exact (csInf_le ⟨0,fun _ hu => hu.1⟩ (he z)).trans_lt (ht.trans_le hb)

theorem Exact.refine (h : Exact p r k) (hr : 0 < r) (hp : Preserves p q) :
    ∃ u, 0 < u ∧ Exact q u k := by
  let F := univ.filter fun D : Finset W => #D ≤ k
  obtain ⟨D,hd,hm⟩ := exists_min_image F (fun D => bare q (univ \ D))
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  let S := univ \ D
  let R := bare q S
  have hu : Real.sqrt r ≤ bare p S := by
    by_contra! e
    obtain ⟨x,hx⟩ := bare_witness e
    apply h.1
    refine ⟨D,(mem_filter.mp hd).2,x,fun i _ hi => ?_⟩
    exact (Real.lt_sqrt dist_nonneg).mp (hx i (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
  have hR : 0 < R := by
    have he := hp ∅ S (by rw [bare_empty]; exact (Real.sqrt_pos_of_pos hr).trans_le hu)
    rwa [bare_empty] at he
  refine ⟨R^2,sq_pos_of_pos hR,?_,fun z => ?_⟩
  · rintro ⟨C,hc,x,hx⟩
    have he : R ≤ bare q (univ \ C) := hm C (mem_filter.mpr ⟨mem_univ _,hc⟩)
    refine he.not_gt (bare_lt hR (x:=x) ?_)
    intro i hi
    nlinarith [hx i trivial (mem_sdiff.mp hi).2]
  obtain ⟨C,hc,x,hx⟩ := h.2 z
  let T := univ.erase z \ C
  have hl : bare p T < Real.sqrt r := by
    refine bare_lt (Real.sqrt_pos_of_pos hr) (x:=x) ?_
    intro i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    exact (Real.lt_sqrt dist_nonneg).mpr (hx i (mem_erase.mp hi).1 hj)
  obtain ⟨y,hy⟩ := bare_witness (hp T S (hl.trans_le hu))
  refine ⟨C,hc,y,fun i hi hj => ?_⟩
  have he : dist (q i) y < R := hy i (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,hj⟩)
  exact pow_lt_pow_left₀ he dist_nonneg (by decide)

#print axioms Exact.refine

end ExtremeBalls

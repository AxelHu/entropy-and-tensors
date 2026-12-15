import ExtremeBalls.Boundary

/-! The same Erdős–Gallai number bounds any set of extreme labels, without a nondegeneracy assumption. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

open ToleranceTrees
variable {W E : Type} [Fintype W]
  [NormedAddCommGroup E]
  {p : W → E} {r : ℝ} {k : ℕ}

lemma feasible_nonempty (p : W → E) (k : ℕ) (S : Finset W) :
    (feasible p k S).Nonempty := by
  let f := fun i => dist (p i) 0 ^ 2
  let J := insert (0:ℝ) (univ.image f)
  obtain ⟨a,_,hm⟩ := exists_max_image J id (insert_nonempty _ _)
  exact ⟨a,hm _ (mem_insert_self _ _),∅,by simp,0,fun i _ _ =>
    hm (f i) (mem_insert_of_mem (mem_image_of_mem f (mem_univ i)))⟩

lemma radius_nonneg (p : W → E) (k : ℕ) (S : Finset W) : 0 ≤ radiusSq p k S :=
  le_csInf (feasible_nonempty _ _ _) fun _ hu => hu.1

lemma fit_below {S : Finset W} (h : radiusSq p k S < r) :
    Fits p r k (· ∈ S) := by
  obtain ⟨u,⟨_,D,hd,x,hx⟩,hl⟩ := exists_lt_of_csInf_lt (feasible_nonempty _ _ _) h
  exact ⟨D,hd,x,fun i hi he => (hx i hi he).trans_lt hl⟩

lemma fail_below (hr : 0 < r) (h : r = radiusSq p k univ) :
    ¬ Fits p r k (fun _ => True) := by
  rintro ⟨D,hd,x,hx⟩
  let f := fun i => if i ∈ D then 0 else dist (p i) x ^ 2
  have hf : ∀ i, f i < r := fun i => by
    unfold f
    split
    · exact hr
    exact hx _ trivial (by assumption)
  obtain ⟨u,hu,h',he⟩ := common hr hf
  have ht : u ∈ feasible p k univ :=
    ⟨hu.le,D,hd,x,fun i _ hi => by simpa [f,hi] using he i⟩
  exact h'.not_ge (h.le.trans (csInf_le ⟨0,fun _ hv => hv.1⟩ ht))

lemma AllExtreme.exact [Nonempty W] (h : AllExtreme p k) :
    Exact p (radiusSq p k univ) k ∧ 0 < radiusSq p k univ := by
  obtain ⟨i⟩ := ‹Nonempty W›
  have hr := (radius_nonneg _ _ _).trans_lt (h i)
  refine ⟨⟨fail_below hr rfl,fun z => ?_⟩,hr⟩
  obtain ⟨D,hd,x,hx⟩ := fit_below (h z)
  exact ⟨D,hd,x,fun i hi => hx i (mem_erase.mpr ⟨hi,mem_univ _⟩)⟩

theorem upper [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (h : AllExtreme p k) :
    Fintype.card W ≤ ToleranceClocks.eta (Module.finrank ℝ E + 1) (k+1) := by
  cases isEmpty_or_nonempty W with
  | inl he => simp
  | inr he =>
    obtain ⟨hx,hr⟩ := h.exact
    obtain ⟨b,_,hb⟩ := hx.boundary hr
    have he : ToleranceClocks.Realizes (fun i => Metric.closedBall (p i) b) (balls p b) :=
      ⟨fun _ => convex_closedBall _ _,fun _ => ToleranceClocks.mem_nerveOf⟩
    have hg := ToleranceClocks.convex_tolerance he k
    have hl := ToleranceClocks.eta_lower (Module.finrank ℝ E) k
    by_contra! hn
    exact boundary_lb hb (by omega) hg

#print axioms upper

end ExtremeBalls

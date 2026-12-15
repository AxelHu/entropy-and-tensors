import ToleranceClocks.Weights
import ToleranceClocks.Colour
import ToleranceClocks.Euclidean

/-! For convex sets the colourful conclusion spends a single common weighted budget. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V I : Type} [DecidableEq V] [Fintype V] {E : Type*}
  {C : V → Set E} {S : Finset V} {w : V → ℕ} {t : ℕ}

def nerveOf (C : V → Set E) :=
  univ.filter fun S : Finset V => ∃ x : E, ∀ i ∈ S, x ∈ C i

def affordable (C : V → Set E) (w : V → ℕ) (t : ℕ) (S : Finset V) :=
  ∃ x : E, ∑ i ∈ S.filter (fun i => x ∉ C i), w i ≤ t

omit [DecidableEq V] in
@[simp] lemma mem_nerveOf : S ∈ nerveOf C ↔ ∃ x : E, ∀ i ∈ S, x ∈ C i := by
  simp [nerveOf]

lemma weighted_mem : S ∈ weighted w t (nerveOf C) ↔ affordable C w t S := by
  rw [weighted,mem_filter]
  constructor
  · rintro ⟨_,T,ht,_,hb⟩
    obtain ⟨x,hx⟩ := mem_nerveOf.mp ht
    refine ⟨x,le_trans (sum_le_sum_of_subset ?_) hb⟩
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hi,fun e => h (hx _ e)⟩
  rintro ⟨x,hx⟩
  let T := S.filter fun i => x ∈ C i
  refine ⟨mem_univ _,T,mem_nerveOf.mpr ⟨x,fun _ h => (mem_filter.mp h).2⟩,
    filter_subset _ _,le_trans (sum_le_sum_of_subset ?_) hx⟩
  intro i hi
  obtain ⟨hi,h⟩ := mem_sdiff.mp hi
  exact mem_filter.mpr ⟨hi,fun e => h (mem_filter.mpr ⟨hi,e⟩)⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem convex_weighted (h : ∀ i, Convex ℝ (C i)) (w : V → ℕ) (t : ℕ) :
    Presented (weighted w t (nerveOf C)) (eta (Module.finrank ℝ E + 1) (t+1) - 1) :=
  weighted_transfer (convex_clock (C:=C) ⟨h,fun _ => mem_nerveOf⟩) _ _

theorem colourful [DecidableEq I] (h : ∀ i, Convex ℝ (C i)) (χ : V → I)
    (hw : ∀ S, rainbow χ S → #S ≤ eta (Module.finrank ℝ E + 1) (t+1) →
      affordable C w t S) :
    ∃ L : Finset I, #L < eta (Module.finrank ℝ E + 1) (t+1) ∧
      affordable C w t {x ∈ (univ : Finset V) | χ x ∉ L} := by
  have hl := eta_lower (Module.finrank ℝ E) t
  obtain ⟨L,hL,he⟩ := colour (convex_weighted h w t) χ
    (fun S hs hn => weighted_mem.mpr (hw S hs (by omega)))
  exact ⟨L,by omega,weighted_mem.mp he⟩

#print axioms convex_weighted
#print axioms colourful

end ToleranceClocks

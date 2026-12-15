import ToleranceClocks.Basin

/-! A single finite witness list suffices, without closedness or boundedness assumptions. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Realizes (C : V → Set E) (K : Family V) : Prop where
  convex : ∀ i, Convex ℝ (C i)
  nerve : ∀ S, S ∈ K ↔ ∃ x : E, ∀ i ∈ S, x ∈ C i

structure Model (V : Type) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Family V) where
  X : Set E
  cp : IsCompact X
  cv : Convex ℝ X
  ne : X.Nonempty
  C : V → Set E
  finite : ∀ i, IsCompact (C i)
  convex : ∀ i, Convex ℝ (C i)
  yes : ∀ S ∈ K, ∃ x ∈ X, ∀ i ∈ S, x ∈ C i
  no : ∀ S ∉ K, ∀ x : E, ∃ i ∈ S, x ∉ C i

theorem compact_model [Fintype V] {K : Family V} {C : V → Set E} (h : Realizes C K) :
    Nonempty (Model V E K) := by
  have wit (S : Finset V) : ∃ x : E, S ∈ K → ∀ i ∈ S, x ∈ C i := by
    by_cases hs : S ∈ K
    · obtain ⟨x,hx⟩ := (h.nerve S).mp hs
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun e => (hs e).elim⟩
  choose y hy using wit
  let Y := Set.range y
  have hf : Y.Finite := Set.finite_range y
  let P (i : V) := convexHull ℝ (Y ∩ C i)
  have hp (i : V) : P i ⊆ C i := convexHull_min Set.inter_subset_right (h.convex i)
  refine ⟨convexHull ℝ Y,hf.isCompact_convexHull ℝ,convex_convexHull ℝ _,
    ⟨y ∅,subset_convexHull _ _ ⟨∅,rfl⟩⟩,P,
    fun i => (hf.inter_of_left (C i)).isCompact_convexHull ℝ,fun _ => convex_convexHull _ _,
    ?_,?_⟩
  · intro S hs
    exact ⟨y S,subset_convexHull _ _ ⟨S,rfl⟩,fun i hi =>
      subset_convexHull _ _ ⟨⟨S,rfl⟩,hy S hs i hi⟩⟩
  intro S hs x
  by_contra hn
  push Not at hn
  exact hs ((h.nerve S).mpr ⟨x,fun i hi => hp i (hn i hi)⟩)

end ToleranceClocks

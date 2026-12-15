import ToleranceClocks.Clean

/-! The fixed constraint is essential at every feasible optimum. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

namespace Basin
variable {p : Basin V E} {r : V → ℝ} {S T : Finset V} {x : E}

structure FitsSets (p : Basin V E) (K : Family V) : Prop where
  floor : ∀ x ∈ p.X, 0 ≤ p.fee none x ∧ p.fee none x < 1
  yes : ∀ S ∈ K, ∃ x ∈ p.X, ∀ i ∈ S, p.fee (some i) x < 1
  no : ∀ S ∉ K, ∀ x ∈ p.X, ∃ i ∈ S, 3 < p.fee (some i) x

variable {K : Family V}

omit [DecidableEq V] in
@[simp] lemma fixed (p : Basin V E) (r : V → ℝ) (x : E) :
    p.bill r none x = p.fee none x := by simp [bill]

omit [DecidableEq V] in
@[simp] lemma ordinary (p : Basin V E) (r : V → ℝ) (i : V) (x : E) :
    p.bill r (some i) x = p.fee (some i) x - r i := rfl

lemma nonnegative (h : FitsSets p K) (r : V → ℝ) (S : Finset V) :
    0 ≤ p.val r S := by
  have ht := p.term r (ground S)
  rw [fixed] at ht
  exact (h.floor _ (p.inside r S)).1.trans ht

omit [DecidableEq V] in
lemma slack (h : FitsSets p K) (hr : valid r) (hs : S ∈ K) :
    ∃ x ∈ p.X, ∀ i ∈ S, p.bill r (some i) x < 0 := by
  obtain ⟨x,hx,ht⟩ := h.yes S hs
  exact ⟨x,hx,fun i hi => sub_neg.mpr ((ht _ hi).trans (hr i).1)⟩

theorem threshold (h : FitsSets p K) (hr : valid r) (S : Finset V) :
    S ∈ K ↔ p.val r S < 1 := by
  constructor
  · intro hs
    obtain ⟨x,hx,ht⟩ := slack h hr hs
    apply all_lt hx
    intro i hi
    cases i with
    | none =>
      rw [fixed]
      exact (h.floor x hx).2
    | some i => exact (ht _ (active.mp hi)).trans zero_lt_one
  intro e
  by_contra hn
  obtain ⟨i,hi,h'⟩ := h.no S hn _ (p.inside r S)
  have ht := p.term r (active.mpr hi)
  rw [ordinary] at ht
  linarith [(hr i).2]

end Basin

end ToleranceClocks

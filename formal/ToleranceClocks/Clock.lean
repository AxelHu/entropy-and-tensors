import ToleranceTrees.Collapse

/-! Monotone scores with interval fibres. All subsets, including nonfaces, have a score. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type}

structure Clock (V : Type) where
  score : Finset V → ℕ
  lo : ℕ → Finset V
  hi : ℕ → Finset V
  mono : Monotone score
  read : ∀ S T, score T = score S ↔ lo (score S) ⊆ T ∧ T ⊆ hi (score S)

structure Fits (c : Clock V) (K : Family V) (d : ℕ) : Prop where
  closed : Closed K
  stable : ∀ S ∈ K, ∀ T, c.score T = c.score S → T ∈ K
  cheap : ∀ S ∈ K, #(c.lo (c.score S)) ≤ d
  cost : ∀ S, #(c.lo (c.score S)) ≤ d+1

def Presented (K : Family V) (d : ℕ) := ∃ c : Clock V, Fits c K d

namespace Clock

variable (c : Clock V) {i : ℕ} {S : Finset V}

lemma locate (e : c.score S = i) : c.lo i ⊆ S ∧ S ⊆ c.hi i :=
  e ▸ (c.read S S).mp rfl

lemma base (e : c.score S = i) : c.score (c.lo i) = i := by
  have h := c.locate e
  rw [← e]
  apply (c.read _ _).mpr
  rw [e]
  exact ⟨Subset.rfl,h.1.trans h.2⟩

lemma rerun (e : c.score S = i) {T : Finset V} (hl : c.lo i ⊆ T) (hh : T ⊆ c.hi i) :
    c.score T = i := by
  rw [← e,c.read,e]
  exact ⟨hl,hh⟩

end Clock

variable [DecidableEq V] {K : Family V} {d : ℕ}

lemma assemble (h : Presented K d) : Piece d K := by
  obtain ⟨c,hc⟩ := h
  suffices ∀ L : Family V, L ⊆ K →
      (∀ S ∈ L, ∀ T, c.score T = c.score S → T ∈ L) → Piece d L from
    this K Subset.rfl hc.stable
  intro L
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro hl hs
    rcases eq_empty_or_nonempty L with rfl | hn
    · exact .empty
    obtain ⟨S,hS,hm⟩ := exists_max_image _ c.score hn
    let P := L.filter fun T => c.score T = c.score S
    let Q := L.filter fun T => c.score T ≠ c.score S
    have hp : Piece d P := by
      refine Piece.interval (b:=c.hi (c.score S)) (hc.cheap S (hl hS)) ?_
      intro T
      rw [← c.read]
      exact ⟨fun e => (mem_filter.mp e).2,fun e => mem_filter.mpr ⟨hs _ hS _ e,e⟩⟩
    have hq : Q ⊂ L := ⟨filter_subset _ _, fun e => (mem_filter.mp (e hS)).2 rfl⟩
    have g := ih Q hq (hq.1.trans hl) (by
      intro U hu T he
      exact mem_filter.mpr ⟨hs _ (hq.1 hu) _ he,fun hh =>
        (mem_filter.mp hu).2 (he.symm.trans hh)⟩)
    rw [show L = P ∪ Q by ext; simp only [P,Q,mem_union,mem_filter]; tauto]
    apply hp.join g
    intro T ht U hu e
    exact (mem_filter.mp hu).2 (le_antisymm (hm _ (hq.1 hu))
      (((mem_filter.mp ht).2).symm.le.trans (c.mono e)))

theorem collapse (h : Presented K d) : Collapses d K := (assemble h).ends

#print axioms collapse

end ToleranceClocks

import ToleranceClocks.Clock
import ToleranceClocks.Critical

/-! The surviving ranks have private deletion witnesses. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] {c : Clock V} {t : ℕ} {S D : Finset V}
  {I : Finset ℕ} {i j : ℕ}

def Listable (c : Clock V) (t : ℕ) (S : Finset V) (I : Finset ℕ) :=
  ∀ i ∈ I, ∃ D, Witness t I c.lo i D ∧ c.score (S \ D) = i

def Winners (c : Clock V) (t : ℕ) (S : Finset V) (I : Finset ℕ) :=
  Listable c t S I ∧ ∀ D, #D ≤ t → ¬Covers I c.lo D

lemma Winners.critical (h : Winners c t S I) : Critical t I c.lo := by
  refine ⟨?_,h.2⟩
  intro i hi
  obtain ⟨D,hd,_⟩ := h.1 i hi
  exact ⟨D,hd⟩

lemma Listable.used (h : Listable c t S I) (hi : i ∈ I) : c.lo i ⊆ S := by
  obtain ⟨D,_,e⟩ := h i hi
  exact (c.locate e).1.trans sdiff_subset

lemma Listable.rate (h : Listable c t S I) (hi : i ∈ I) : c.score (c.lo i) = i := by
  obtain ⟨_,_,e⟩ := h i hi
  exact c.base e

lemma Listable.obstruction (h : Listable c t S I) (hi : i ∈ I)
    {U : Finset V} (hs : S ⊆ U) (hd : Disjoint D (c.lo i)) :
    i ≤ c.score (U \ D) := by
  have ht : c.lo i ⊆ U \ D := fun x hx =>
    mem_sdiff.mpr ⟨hs (h.used hi hx),fun e => disjoint_left.mp hd e hx⟩
  exact (h.rate hi).symm.le.trans (c.mono ht)

lemma own (e : c.score (S \ D) = i) : Disjoint D (c.lo i) :=
  disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((c.locate e).1 hy)).2 hx

lemma choose_next (h : Listable c t S I)
    (e : c.score (S \ D) = j) (hd : #D ≤ t)
    (hc : Covers I c.lo D) (hl : ∀ i ∈ I, i < j) :
    Listable c t S (insert j I) := by
  have hh : Listable c t S {j} := by
    intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨D,⟨hd,own e,fun _ ht hne => (hne (mem_singleton.mp ht)).elim⟩,e⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi'
  · refine ⟨D,⟨hd,own e,?_⟩,e⟩
    exact fun k hk ne => hc _ ((mem_insert.mp hk).resolve_left ne)
  obtain ⟨E,hw,he⟩ := h _ hi'
  refine ⟨E,⟨hw.1,hw.2.1,?_⟩,he⟩
  intro k hk ne
  rcases mem_insert.mp hk with rfl|hk
  · by_contra hn
    have h' := hh.obstruction (mem_singleton_self _) Subset.rfl (missed.mp hn)
    rw [he] at h'
    exact (hl _ hi').not_ge h'
  exact hw.2.2 _ hk ne

end ToleranceClocks

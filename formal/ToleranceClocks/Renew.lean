import ToleranceClocks.Priority

/-! All chosen bases must be kept. Every label fitting all chosen maxima can be freely added. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V]
  {c : Clock V} {I : Finset ℕ} {S T : Finset V} {t : ℕ}

def panel (c : Clock V) (I : Finset ℕ) :=
  univ.filter fun x => ∀ i ∈ I, x ∈ c.hi i

def paid (c : Clock V) (S : Finset V) (I : Finset ℕ) :=
  I.biUnion c.lo ∪ (S \ panel c I)

lemma Listable.paid_sub (h : Listable c t S I) : paid c S I ⊆ S := by
  apply union_subset _ sdiff_subset
  intro x hx
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hx
  exact h.used hi ht

lemma Winners.renew (h : Winners c t S I) (hl : paid c S I ⊆ T)
    (hu : T ⊆ S ∪ panel c I) : Winners c t T I := by
  refine ⟨?_,h.2⟩
  intro i hi
  obtain ⟨D,hd,he⟩ := h.1 _ hi
  refine ⟨D,hd,c.rerun he ?_ ?_⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨hl (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hx⟩)),
      fun e => disjoint_left.mp hd.2.1 e hx⟩
  intro x hx
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
  rcases mem_union.mp (hu ht) with hs|hs
  · exact (c.locate he).2 (mem_sdiff.mpr ⟨hs,hn⟩)
  exact (mem_filter.mp hs).2 _ hi

lemma paid_eq (hl : paid c S I ⊆ T) (hu : T ⊆ S ∪ panel c I) :
    paid c T I = paid c S I := by
  ext x
  simp only [paid,mem_union,mem_sdiff] at *
  have h (e : x ∈ S) (e' : x ∉ panel c I) :=
    hl (mem_union_right _ (mem_sdiff.mpr ⟨e,e'⟩))
  have h' (e : x ∈ T) := mem_union.mp (hu e)
  tauto

lemma paid_iff (hs : Listable c t S I) (h : Listable c t T I) :
    paid c T I = paid c S I ↔ paid c S I ⊆ T ∧ T ⊆ S ∪ panel c I := by
  refine ⟨fun e => ⟨e ▸ h.paid_sub,?_⟩,fun he => paid_eq he.1 he.2⟩
  intro x hx
  by_cases he : x ∈ panel c I
  · exact mem_union_right _ he
  have hp : x ∈ paid c T I := mem_union_right _ (mem_sdiff.mpr ⟨hx,he⟩)
  rw [e] at hp
  exact mem_union_left _ (hs.paid_sub hp)

end ToleranceClocks

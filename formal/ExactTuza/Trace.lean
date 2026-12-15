import ExactTuza.SmallSlack

/-! Intersect the large sides with the entire short-side union. Outside parts count without loss precisely when disjoint. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def trace (s : Sys ι V a b) : Sys ι V a b where
  I := s.I
  B := fun i => s.B i ∩ s.Y
  Q := s.Q
  cross := s.cross.restrict
  lim := fun i hi => (card_le_card inter_subset_left).trans (s.lim i hi)
  width := s.width

def outer (s : Sys ι V a b) (i : ι) := s.B i \ s.Y
def separate (s : Sys ι V a b) :=
  (∀ i ∈ s.I, #(s.B i) = a) ∧ (↑s.I : Set ι).PairwiseDisjoint s.outer
def objective (s : Sys ι V a b) (v : ℝ) := (#s.space:ℝ)+v* #s.I

lemma space_size (s : Sys ι V a b) : #s.space = #s.Y + #(s.I.biUnion s.outer) := by
  have he : s.space = s.Y ∪ s.I.biUnion s.outer := by
    ext x
    constructor
    · intro hx
      by_cases hy : x ∈ s.Y
      · exact mem_union_left _ hy
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp ((mem_union.mp hx).resolve_right hy)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨he,hy⟩⟩)
    intro hx
    rcases mem_union.mp hx with h|h
    · exact mem_union_right _ h
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp he).1⟩)
  rw [he,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,he⟩ := mem_biUnion.mp hy
  exact (mem_sdiff.mp he).2 hx

lemma union_tight {A : ι → Finset V} {I : Finset ι}
    (he : #(I.biUnion A) = ∑ i ∈ I, #(A i)) : (↑I : Set ι).PairwiseDisjoint A := by
  let U : Finset (Σ _ : ι, V) := I.sigma (fun i => A i)
  let f : (Σ _ : ι, V) → V := fun u => u.2
  have hr : U.image f = I.biUnion A := by
    ext x
    constructor
    · intro h
      obtain ⟨⟨i,y⟩,hi,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨i,(mem_sigma.mp hi).1,(mem_sigma.mp hi).2⟩
    intro h
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp h
    exact mem_image.mpr ⟨⟨i,x⟩,mem_sigma.mpr ⟨hi,hy⟩,rfl⟩
  have hh : Set.InjOn f ↑U := card_image_iff.mp (by rw [hr,he]; exact (card_sigma _ _).symm)
  refine pairwiseDisjoint_iff.mpr ?_
  intro i hi j hj hn
  obtain ⟨x,hx⟩ := hn
  have hl : (⟨i,x⟩ : Σ _ : ι, V) ∈ U := mem_sigma.mpr ⟨hi,(mem_inter.mp hx).1⟩
  have hm : (⟨j,x⟩ : Σ _ : ι, V) ∈ U := mem_sigma.mpr ⟨hj,(mem_inter.mp hx).2⟩
  exact congrArg Sigma.fst (hh hl hm rfl)

end Sys

end ExactTuza

import ExtremeBalls.Abstract

/-! For unrestricted monotone objectives, even binary scores attain the universal bound. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical

open ToleranceClocks
variable {W α : Type} [DecidableEq W] {I : Finset α} {E : α → Finset W} {k r : ℕ}

def binary (I : Finset α) (E : α → Finset W) (S : Finset W) :=
  if ∃ i ∈ I, E i ⊆ S then (1:ℕ) else 0

lemma binary_mono (I : Finset α) (E : α → Finset W) : Monotone (binary I E) := by
  intro S T h
  unfold binary
  split
  · rename_i he
    obtain ⟨i,hi,hs⟩ := he
    rw [if_pos ⟨i,hi,hs.trans h⟩]
  exact Nat.zero_le _

lemma binary_small (hs : ∀ i ∈ I, #(E i) = r) : Small (binary I E) r := by
  intro S
  by_cases h : ∃ i ∈ I, E i ⊆ S
  · obtain ⟨i,hi,he⟩ := h
    exact ⟨E i,he,(hs i hi).le,by
      unfold binary
      rw [if_pos ⟨i,hi,Subset.rfl⟩,if_pos ⟨i,hi,he⟩]⟩
  refine ⟨∅,empty_subset _,by simp,le_antisymm (binary_mono _ _ (empty_subset _)) ?_⟩
  simp [binary,h]

lemma binary_drops (h : Critical k I E) :
    Drops (binary I E) (I.biUnion E) (I.biUnion E) 1 k := by
  constructor
  · intro D hd
    obtain ⟨i,hi,h'⟩ := not_cover h hd
    have he : E i ⊆ I.biUnion E \ D := fun _ hm =>
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hm⟩,fun hd' => disjoint_left.mp h' hd' hm⟩
    unfold binary
    rw [if_pos ⟨i,hi,he⟩]
  intro x hx
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
  obtain ⟨D,hd,_,hw⟩ := h.1 i hi
  refine ⟨D,hd,?_⟩
  unfold binary
  rw [if_neg]
  · decide
  rintro ⟨j,hj,hs⟩
  by_cases e : j=i
  · subst j
    exact notMem_erase _ _ (mem_sdiff.mp (hs he)).1
  obtain ⟨y,hy,hy'⟩ := hw j hj e
  exact (mem_sdiff.mp (hs hy)).2 hy'

theorem abstract_attained (d k : ℕ) :
    ∃ (W : Type) (_ : DecidableEq W) (S : Finset W) (g : Finset W → ℕ),
      #S = eta (d+1) (k+1) ∧ Monotone g ∧ Small g (d+1) ∧ Drops g S S 1 k := by
  obtain ⟨α,V,hv,I,P,h,hp,he⟩ := attained d k
  exact ⟨V,hv,_,_,he.symm,binary_mono I P,binary_small hp,binary_drops h⟩

#print axioms abstract_attained

end ExtremeBalls

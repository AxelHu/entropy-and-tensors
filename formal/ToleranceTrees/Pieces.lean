import ToleranceTrees.Outside

/-! Remove larger outside sets first. Between distinct outside sets only inclusion matters. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {P I : Family V} {x A S : Finset V} {t d : ℕ}

lemma Piece.group (f : Finset V → Family V) (g : Finset V → Finset V)
    (hg : Monotone g) (hf : ∀ A ∈ I, Piece d (f A))
    (h : ∀ A ∈ I, ∀ S ∈ f A, g S = A) :
    Piece d (I.biUnion f) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases eq_empty_or_nonempty I with rfl | he
    · simp only [biUnion_empty]
      exact .empty
    obtain ⟨A,ha,hm⟩ := exists_max_image I Finset.card he
    have hb := ih _ (erase_ssubset ha)
      (fun B hB => hf B (mem_of_mem_erase hB)) (fun B hB => h B (mem_of_mem_erase hB))
    have hu : I.biUnion f = f A ∪ (I.erase A).biUnion f := by
      conv => lhs; rw [← insert_erase ha,biUnion_insert]
    rw [hu]
    apply (hf _ ha).join hb
    intro S hs T ht hst
    obtain ⟨B,hB,hT⟩ := mem_biUnion.mp ht
    have hh := hg hst
    rw [h _ ha _ hs,h _ (mem_of_mem_erase hB) _ hT] at hh
    exact (mem_erase.mp hB).1 (eq_of_subset_of_card_le hh (hm _ (mem_of_mem_erase hB))).symm

def fresh_faces [Fintype V] (t : ℕ) (P : Family V) (x : Finset V) :=
  univ.filter fun S : Finset V => #(S \ x) ≤ t ∧ reject t P S

@[simp] lemma mem_fresh_faces [Fintype V] :
    S ∈ fresh_faces t P x ↔ #(S \ x) ≤ t ∧ reject t P S := by simp [fresh_faces]

lemma fresh_piece [Fintype V] (x : Finset V) (t : ℕ)
    (h : P = ∅ ∨ ∃ p ∈ P, Rooted P ∧ Link x p P) :
    Piece (2*t+1) (fresh_faces t P x) := by
  let I := univ.filter fun A : Finset V => #A ≤ t ∧ Disjoint A x
  let f := fun A => region t P A (A ∪ x)
  have hd (A) (hA : A ∈ I) (S) (hS : S ∈ f A) : S \ x = A := by
    obtain ⟨⟨hl,hu⟩,_⟩ := mem_region.mp hS
    have h' := disjoint_left.mp (mem_filter.mp hA).2.2
    ext v
    exact ⟨fun hv => (mem_union.mp (hu (mem_sdiff.mp hv).1)).resolve_right
      (mem_sdiff.mp hv).2,fun hv => mem_sdiff.mpr ⟨hl hv,h' hv⟩⟩
  have he : fresh_faces t P x = I.biUnion f := by
    ext S
    rw [mem_fresh_faces,mem_biUnion]
    constructor
    · rintro ⟨hs,hr⟩
      refine ⟨S \ x,mem_filter.mpr ⟨mem_univ _,hs,sdiff_disjoint⟩,
        mem_region.mpr ⟨⟨sdiff_subset,?_⟩,hr⟩⟩
      intro v hv
      by_cases h : v ∈ x
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩)
    rintro ⟨A,hA,hS⟩
    rw [hd _ hA _ hS]
    exact ⟨(mem_filter.mp hA).2.1,(mem_region.mp hS).2⟩
  rw [he]
  exact Piece.group f (fun S => S \ x) (fun _ _ hs => sdiff_subset_sdiff hs Subset.rfl)
    (fun _ ha => tree_piece h (mem_filter.mp ha).2.1) hd

end ToleranceTrees

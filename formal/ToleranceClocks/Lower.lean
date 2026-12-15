import ToleranceClocks.Padding

/-! At least t + 1 labels are possible, and the defining supremum is attained. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

lemma singles (t : ℕ) :
    Critical t (univ : Finset (Fin (t+1))) (fun i => {i}) := by
  constructor
  · intro i hi
    refine ⟨univ.erase i,?_,?_,?_⟩
    · simp
    · simp
    intro j hj e
    exact ⟨j,by simp,mem_erase.mpr ⟨e,hj⟩⟩
  intro D hd hc
  have e : (univ : Finset (Fin (t+1))) ⊆ D := by
    intro i hi
    obtain ⟨x,hx,h⟩ := hc i hi
    rwa [← mem_singleton.mp hx]
  have := (card_le_card e).trans hd
  simp at this

lemma eta_lower (d t : ℕ) : t+1 ≤ eta (d+1) (t+1) := by
  let T := Fin (t+1)
  let E (i : T) := ({i} : Finset T)
  have hp := pad_critical (singles t) (fun i _ => singleton_nonempty i) (d+1)
  have h := support_le hp (fun _ _ => pad_size (by simp))
  have hs : (univ : Finset T).image Sum.inl ⊆ univ.biUnion (pad (d+1) E) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨i,hi,old_mem.mpr (mem_singleton_self _)⟩
  have e := (card_le_card hs).trans h
  simpa only [card_image_of_injective _ Sum.inl_injective,card_univ,T,Fintype.card_fin] using e

lemma attained (d t : ℕ) : eta (d+1) (t+1) ∈ sizes (d+1) t := by
  have h := pad_critical (singles t) (fun i _ => singleton_nonempty i) (d+1)
  exact Nat.sSup_mem ⟨_,_,_,inferInstanceAs
    (DecidableEq (Fin (t+1) ⊕ Fin (t+1) × ℕ)),_,_,h,(fun _ _ => pad_size (by simp)),rfl⟩ (bounded _ _)

#print axioms padded
#print axioms attained

end ToleranceClocks

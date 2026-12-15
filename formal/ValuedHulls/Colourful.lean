import ValuedHulls.Packing

/-! The colourful Tverberg conjecture over valued fields (Chernikov--Mennen 5.5),
with (r-2)(d+1)+2 members in each colour, and an input vertex as common point. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E D K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype D] [Fintype E]

theorem colourful (ν : Valuation K Γ) (v : Option D → E → D → K) {s : ℕ}
    (ht : (Fintype.card D + 1)*s + 2 ≤ Fintype.card E) :
    ∃ F : Finset (Option D → E), #F = s+2 ∧ Apart F ∧
      ∃ q ∈ F, ∃ j, ∀ f ∈ F, Rainbow ν v f (v j (q j)) := by
  let m := Fintype.card D + 1
  obtain ⟨q,F,hf,_,hd,h⟩ := pack ν v (fun _ => univ) (n:=m*s+1)
    (by intro _; rw [card_univ]; exact ht)
  let A := fun j => F.filter (fun f => Rainbow ν v f (v j (q j)))
  have hu : F ⊆ univ.biUnion A := by
    intro f h'
    obtain ⟨j,hj⟩ := (h f h').2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨h',hj⟩⟩
  have hx : ∃ j, s+1 ≤ #(A j) := by
    by_contra! he
    have ha : #F ≤ ∑ _j : Option D, s := by
      apply (card_le_card hu).trans
      apply Finset.card_biUnion_le.trans
      exact sum_le_sum (fun j _ => Nat.le_of_lt_succ (he j))
    rw [hf,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_option] at ha
    exact (Nat.not_succ_le_self _ ha)
  obtain ⟨j,hj⟩ := hx
  obtain ⟨B,hb,hB⟩ := exists_subset_card_eq hj
  have hh (f) (hf : f ∈ B) : f ∈ F ∧ Rainbow ν v f (v j (q j)) :=
    mem_filter.mp (hb hf)
  have ne (f) (hf : f ∈ B) (i) : f i ≠ q i := ((h f (hh f hf).1).1 i).2
  have hq : q ∉ B := fun h => ne q h none rfl
  refine ⟨insert q B,by rw [card_insert_of_notMem hq,hB],?_,q,mem_insert_self _ _,j,?_⟩
  · intro f hf' g hg hfg i
    rcases mem_insert.mp hf' with rfl | h'
    · rcases mem_insert.mp hg with rfl | h''
      · exact (hfg rfl).elim
      exact (ne _ h'' i).symm
    rcases mem_insert.mp hg with rfl | h''
    · exact ne _ h' i
    exact hd _ (hh _ h').1 _ (hh _ h'').1 hfg i
  intro f h'
  rcases mem_insert.mp h' with rfl | e
  · exact through _ _ _ _
  exact (hh f e).2

#print axioms colourful

end ValuedHulls

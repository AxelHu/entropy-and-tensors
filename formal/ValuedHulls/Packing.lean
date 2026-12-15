import ValuedHulls.Rainbow

/-! Repeated absorption gives disjoint transversals, each covering a vertex of a final transversal. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E D K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype D] [Fintype E]

def Apart (F : Finset (Option D → E)) :=
  ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ j, f j ≠ g j

lemma pack (ν : Valuation K Γ) (v : Option D → E → D → K)
    (S : Option D → Finset E) {n : ℕ} (hs : ∀ i, n < #(S i)) :
    ∃ q : Option D → E, ∃ F : Finset (Option D → E),
      #F = n ∧ (∀ i, q i ∈ S i) ∧ Apart F ∧
      ∀ f ∈ F, (∀ i, f i ∈ S i ∧ f i ≠ q i) ∧ ∃ j, Rainbow ν v f (v j (q j)) := by
  induction n generalizing S with
  | zero =>
    choose q hq using fun i => card_pos.mp (hs i)
    exact ⟨q,∅,by simp,hq,by simp [Apart],by simp⟩
  | succ n ih =>
    have hh (i) := card_pos.mp ((Nat.succ_pos n).trans (hs i))
    obtain ⟨a,ha,j,hj⟩ := absorbs_colour ν v S hh
    let T := fun i => (S i).erase (a i)
    have ht (i) : n < #(T i) := by
      rw [show T i = (S i).erase (a i) from rfl, card_erase_of_mem (ha i)]
      have := hs i
      omega
    obtain ⟨q,F,hF,hq,hd,hf⟩ := ih T ht
    have he (f) (h : f ∈ F) (i) : f i ≠ a i :=
      (mem_erase.mp (((hf f h).1 i).1)).1
    have hne : a ∉ F := fun h => he a h none rfl
    refine ⟨q,insert a F,by rw [card_insert_of_notMem hne,hF],
      fun i => (mem_erase.mp (hq i)).2,?_,?_⟩
    · intro f hf' g hg' hfg i
      rcases mem_insert.mp hf' with rfl | h
      · rcases mem_insert.mp hg' with rfl | h'
        · exact (hfg rfl).elim
        exact (he _ h' i).symm
      rcases mem_insert.mp hg' with rfl | h'
      · exact he _ h i
      exact hd _ h _ h' hfg i
    intro f h
    rcases mem_insert.mp h with rfl | h
    · exact ⟨fun i => ⟨ha i, (mem_erase.mp (hq i)).1.symm⟩,
        j,hj _ (mem_erase.mp (hq j)).2⟩
    exact ⟨fun i => ⟨(mem_erase.mp (((hf _ h).1 i).1)).2, ((hf _ h).1 i).2⟩,(hf _ h).2⟩

omit [Fintype E] in
lemma through (ν : Valuation K Γ) (v : Option D → E → D → K)
    (q : Option D → E) (j : Option D) : Rainbow ν v q (v j (q j)) := by
  refine ⟨fun i => if i = j then 1 else 0,?_,by simp,?_⟩
  · intro i
    by_cases e : i = j <;> simp [e,zero_le']
  intro i
  simp

end ValuedHulls

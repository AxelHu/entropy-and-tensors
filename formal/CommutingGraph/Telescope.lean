import CommutingGraph.Charge

/-! Any subset of constraints may be relaxed, with a uniform total charge. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

variable {N J : Subgroup H} {E F : Finset (V × V)} {i j : V}

lemma peel (he : (i,j) ∉ E) (hs : Simple (insert (i,j) E ∪ F))
    (hd : Disjoint (insert (i,j) E) F) :
    i ≠ j ∧ ¬adj E i j ∧ ¬adj F i j ∧ Simple (E ∪ insert (i,j) F) ∧
      Disjoint E (insert (i,j) F) := by
  have hr : (j,i) ∉ insert (i,j) E ∪ F :=
    hs (i,j) (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hu : E ∪ insert (i,j) F = insert (i,j) E ∪ F := by ext; simp
  rw [hu]
  have h₁ : (i,j) ∉ F := Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
  simp only [Finset.mem_union,Finset.mem_insert,Prod.mk.injEq] at hr
  refine ⟨by rintro rfl;tauto,by unfold adj;tauto,by unfold adj;tauto,hs,?_⟩
  refine Finset.disjoint_left.mpr fun a ha hb => ?_
  rcases Finset.mem_insert.mp hb with h|h
  · exact he (h ▸ ha)
  exact Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem ha) h

variable [Fintype V]

theorem telescope (h : stable J N) (hs : Simple (E ∪ F)) (hd : Disjoint E F) :
    mass J N ∅ (E ∪ F) ≤ mass J N E F ∧
      mass J N E F - mass J N ∅ (E ∪ F) ≤ E.card * normed N J J ∧
      (E.Nonempty → N ≠ ⊥ → mass J N ∅ (E ∪ F) < mass J N E F) := by
  induction E using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a E ha ih =>
    obtain ⟨i,j⟩ := a
    obtain ⟨hij,he,hf,hs',hd'⟩ := peel ha hs hd
    have hu : insert (i,j) E ∪ F = E ∪ insert (i,j) F := by ext; simp
    obtain ⟨hl,hr,_⟩ := ih hs' hd'
    have hb := fee_bounds h hij he hf
    have hn := Finset.expect_nonneg (s:=Finset.univ) (fun f _ => (hb f).1)
    have hm := Finset.expect_le Finset.univ_nonempty (fun f _ => (hb f).2)
    rw [fee_mean] at hn hm
    rw [hu,Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine ⟨hl.trans (sub_nonneg.mp hn),by linarith,?_⟩
    intro _ hN
    have hp := expect_strict (fun f => (hb f).1) (fee_strict h hij he hf hN)
    rw [fee_mean] at hp
    exact hl.trans_lt (sub_pos.mp hp)

theorem relax (h : stable J N) (hs : Simple E) :
    mass J N ∅ E ≤ mass J N E ∅ ∧
      mass J N E ∅ - mass J N ∅ E ≤ E.card * normed N J J ∧
      (E.Nonempty → N ≠ ⊥ → mass J N ∅ E < mass J N E ∅) := by
  simpa using telescope h (E:=E) (F:=∅) (by simpa using hs) (by simp)

end CommutingGraph

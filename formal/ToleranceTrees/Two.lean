import ToleranceTrees.One
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

/-! Two disjoint simplices and the impossibility of starting a small collapse on a boundary. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {A B : Finset V} {K : Family V} {d : ℕ}

lemma simplex (A : Finset V) : Collapses d A.powerset := by
  refine .step (a:=∅) (b:=A) (by simp)
    ⟨empty_subset _,by simp,fun _ h _ => mem_powerset.mp h⟩ ?_
  rw [show cut A.powerset ∅ = ∅ by ext; simp [cut]]
  exact .empty

lemma disjoint_pair (h : Disjoint A B) :
    Collapses 1 (A.powerset ∪ B.powerset) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [union_eq_right.mpr (powerset_mono.mpr (empty_subset _))]
    exact simplex _
  | @insert v A hv ih =>
    obtain ⟨hn,hd⟩ := disjoint_insert_left.mp h
    refine .step (a:={v}) (b:=insert v A) (by simp) ?_ ?_
    · refine ⟨by simp,mem_union_left _ (by simp),?_⟩
      intro s hs h'
      rcases mem_union.mp hs with ha | hb
      · exact mem_powerset.mp ha
      exact (hn (mem_powerset.mp hb (singleton_subset_iff.mp h'))).elim
    have he : cut ((insert v A).powerset ∪ B.powerset) {v} = A.powerset ∪ B.powerset := by
      ext s
      simp only [cut,mem_filter,mem_union,mem_powerset,singleton_subset_iff]
      constructor
      · rintro ⟨ha|hb,hv⟩
        · exact .inl fun x hx => (mem_insert.mp (ha hx)).resolve_left (fun e => hv (e ▸ hx))
        exact .inr hb
      rintro (ha|hb)
      · exact ⟨.inl (ha.trans (subset_insert _ _)),fun h => hv (ha h)⟩
      exact ⟨.inr hb,fun h => hn (hb h)⟩
    rw [he]
    exact ih hd

lemma pair_closed (A B : Finset V) : Closed (A.powerset ∪ B.powerset) := by
  intro s t h h'
  simpa only [mem_union,mem_powerset] using
    (show s ⊆ A ∨ s ⊆ B from (mem_union.mp h').imp
      (fun e => h.trans (mem_powerset.mp e)) (fun e => h.trans (mem_powerset.mp e)))

lemma no_start [Fintype V] (hk : univ ∉ K) (hall : ∀ S, #S ≤ d+1 → S ∈ K) :
    ¬Collapses d K := by
  intro h
  cases h with
  | empty => exact notMem_empty _ (hall ∅ (by simp))
  | @step K a b ha hf _ =>
    obtain ⟨v,_,hv⟩ := not_subset.mp (show ¬(univ : Finset V) ⊆ b from
      fun he => hk ((show b = univ from Subset.antisymm (subset_univ b) he) ▸ hf.2.1))
    have ht := hall (insert v a) ((card_insert_le v a).trans (Nat.add_le_add_right ha _))
    exact hv (hf.2.2 _ ht (subset_insert _ _) (mem_insert_self _ _))

end ToleranceTrees

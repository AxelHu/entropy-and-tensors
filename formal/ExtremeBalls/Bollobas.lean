import ExtremeBalls.Weight

/-! The two-sided set-pair inequality, with no uniformity on either side. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {V α : Type} [DecidableEq V] {P Q : α → Finset V} {I : Finset α} {X : Finset V}

def Crossed (I : Finset α) (P Q : α → Finset V) :=
  (∀ i ∈ I, Disjoint (P i) (Q i)) ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ v ∈ P i, v ∈ Q j

omit [DecidableEq V] in
lemma Crossed.single (h : Crossed I P Q) {i : α} (hi : i ∈ I) (he : P i = ∅) :
    I = {i} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hi)
  intro j hj
  apply mem_singleton.mpr
  by_contra hx
  obtain ⟨v,hv,_⟩ := h.2 i hi j hj (Ne.symm hx)
  simp [he] at hv

lemma Crossed.drop (h : Crossed I P Q) (x : V) :
    Crossed (I.filter fun i => x ∉ Q i) (fun i => (P i).erase x) Q := by
  constructor
  · exact fun i hi => (h.1 _ (mem_filter.mp hi).1).mono_left (erase_subset _ _)
  intro i hi j hj he
  obtain ⟨v,hv,hq⟩ := h.2 i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 he
  exact ⟨v,mem_erase.mpr ⟨fun e => (mem_filter.mp hj).2 (e ▸ hq),hv⟩,hq⟩

theorem bollobas (h : Crossed I P Q) (hp : ∀ i ∈ I, P i ⊆ X) (hq : ∀ i ∈ I, Q i ⊆ X) :
    ∑ i ∈ I, mass #(P i) #(Q i) ≤ 1 := by
  induction X using Finset.strongInductionOn generalizing I P with
  | _ X ih =>
    by_cases he : ∃ i ∈ I, P i = ∅
    · obtain ⟨i,hi,h0⟩ := he
      rw [h.single hi h0]
      simp [mass,h0]
    rcases eq_empty_or_nonempty I with rfl|⟨i,hi⟩
    · simp
    have hn (j : α) (hj : j ∈ I) : (P j).Nonempty :=
      nonempty_iff_ne_empty.mpr fun e => he ⟨j,hj,e⟩
    have hm (x : V) (hx : x ∈ X) :
        (∑ j ∈ I, if x ∉ Q j then mass #((P j).erase x) #(Q j) else 0) ≤ 1 := by
      rw [← sum_filter]
      refine ih _ (erase_ssubset hx) (h.drop x) ?_ ?_
      · exact fun j hj => erase_subset_erase _ (hp _ (mem_filter.mp hj).1)
      intro j hj v hv
      exact mem_erase.mpr ⟨fun e => (mem_filter.mp hj).2 (e ▸ hv),
        hq _ (mem_filter.mp hj).1 hv⟩
    have hf := sum_le_sum hm
    rw [sum_const,nsmul_eq_mul,sum_comm] at hf
    have hx : (0:ℝ) < #X := by
      exact_mod_cast card_pos.mpr ((hn i hi).mono (hp i hi))
    apply le_of_mul_le_mul_left _ hx
    rw [mul_sum]
    exact le_trans (le_of_eq (sum_congr rfl (fun j hj =>
      (mass_identity (hn j hj) (h.1 j hj) (hp j hj) (hq j hj)).symm))) hf

#print axioms bollobas

end ExtremeBalls

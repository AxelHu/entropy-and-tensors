import ExtremeBalls.Packing
import ToleranceClocks.Lower

/-! An elementary additive-error estimate for the Erdős–Gallai number at fixed tolerance. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {V α : Type} [DecidableEq V] {P Q : α → Finset V} {I : Finset α} {r k : ℕ}

lemma Crossed.support (h : Crossed I P Q) (hp : ∀ i ∈ I, #(P i) ≤ r)
    (hq : ∀ i ∈ I, #(Q i) ≤ k) :
    #(I.biUnion P ∪ I.biUnion Q) ≤ crown r k + (r+k).choose k * k := by
  let Y := I.biUnion Q
  have hy : #Y ≤ (r+k).choose k * k :=
    (ToleranceClocks.support_bound hq).trans (Nat.mul_le_mul_right _ (h.count hp hq))
  have hx := h.restrict.spare (r:=r)
    (fun i hi => (card_le_card inter_subset_left).trans (hp i hi)) hq
  have he : I.biUnion P ∪ I.biUnion Q ⊆ (I.biUnion (fun i => P i \ Y)) ∪ Y := by
    intro x h
    by_cases hm : x ∈ Y
    · exact mem_union_right _ hm
    obtain ⟨i,hi,h'⟩ := mem_biUnion.mp ((mem_union.mp h).resolve_right hm)
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨h',hm⟩⟩)
  refine (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ hy))
  refine card_biUnion_le.trans ((sum_le_sum ?_).trans hx)
  intro i hi
  have he := card_sdiff_add_card_inter (P i) Y
  have ht := hp i hi
  change #(P i \ Y) ≤ r - #(P i ∩ Y)
  omega

lemma critical_upper (h : ToleranceClocks.Critical k I P) (hp : ∀ i ∈ I, #(P i) = r) :
    #(I.biUnion P) ≤ crown r k + (r+k).choose k * k := by
  have hw (i : α) : ∃ D, i ∈ I → ToleranceClocks.Witness k I P i D := by
    by_cases hi : i ∈ I
    · obtain ⟨D,hD⟩ := h.1 _ hi
      exact ⟨D,fun _ => hD⟩
    exact ⟨∅,fun e => (hi e).elim⟩
  choose Q hQ using hw
  have he : Crossed I P Q :=
    ⟨fun i hi => (hQ _ hi).2.1.symm,fun i hi j hj hne =>
      (hQ _ hj).2.2 i hi hne⟩
  exact le_trans (card_le_card subset_union_left)
    (he.support (fun i hi => (hp i hi).le) (fun i hi => (hQ _ hi).1))

theorem eta_upper (d k : ℕ) :
    ToleranceClocks.eta (d+1) (k+1) ≤ crown (d+1) k + (d+1+k).choose k * k := by
  obtain ⟨α,V,hv,I,P,h,hp,he⟩ := ToleranceClocks.attained d k
  rw [he]
  exact critical_upper h hp

#print axioms eta_upper

end ExtremeBalls

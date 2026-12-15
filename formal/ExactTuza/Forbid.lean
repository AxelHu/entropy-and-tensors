import ExactTuza.Stars

/-! A clean row can exchange a specified vertex while avoiding fewer than 2m forbidden choices. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def banned (s : Sys ι V a b) (m : ℕ) (F : Finset V) :=
  (s.heavy m).biUnion id ∪ ((s.bad.filter fun j => F ⊆ s.Q j).biUnion (fun j => s.Q j \ F))

lemma Clean.light (hi : s.Clean m i) (ht : T ⊆ s.Q i) : T ∉ s.heavy m :=
  fun he => hi.2 (mem_union_right _ (mem_biUnion.mpr ⟨T,he,mem_filter.mpr ⟨hi.1,ht⟩⟩))

lemma Clean.banned_size (hi : s.Clean m i) (hy : y ∈ s.Q i)
    (hd : b^2*s.D < m^2) : #(s.banned m ((s.Q i).erase y)) < 2*m := by
  let F := (s.Q i).erase y
  have hf : F ⊆ s.Q i := erase_subset _ _
  have hn : #F=b-1 := short_face hi.1 hy
  have hb : 0 < b := (card_pos.mpr ⟨y,hy⟩).trans_eq (s.width _ hi.1)
  have ht : #((s.heavy m).biUnion id) < m := by
    have hl : #(s.heavy m)*b < m := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le m)
      calc
        _ = #(s.heavy m)*m*b := by ring
        _ ≤ s.D*b*b := Nat.mul_le_mul_right b (s.heavy_count m hb)
        _ = b^2*s.D := by ring
        _ < m*m := by rwa [← sq]
    exact (ToleranceClocks.support_bound (fun _ hu =>
      (heavy_size hu).le.trans (Nat.sub_le _ _))).trans_lt hl
  let U := s.bad.filter fun j => F ⊆ s.Q j
  have hu : #U < m := by
    apply lt_of_not_ge
    intro e
    exact hi.light hf (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨hf.trans (subset_biUnion_of_mem _ hi.1),hn⟩,e⟩)
  have hs : #(U.biUnion (fun j => s.Q j \ F)) ≤ #U*1 := by
    refine ToleranceClocks.support_bound fun j hj => ?_
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    rw [card_sdiff_of_subset hj',hn,s.width _ (mem_filter.mp hj).1]
    omega
  exact (card_union_le _ _).trans_lt ((add_lt_add ht (hs.trans_lt (by omega))).trans_eq
    (two_mul m).symm)

lemma Clean.exchange (hi : s.Clean m i) (hy : y ∈ s.Q i) (hx : x ∈ s.B i)
    (hf : x ∉ s.banned m ((s.Q i).erase y)) :
    ∃ j, s.Clean m j ∧ s.Q j = insert x ((s.Q i).erase y) ∧ s.A j = s.A i := by
  let F := (s.Q i).erase y
  have hb : 0 < b := (card_pos.mpr ⟨y,hy⟩).trans_eq (s.width _ hi.1)
  have hn : #F=b-1 := short_face hi.1 hy
  have hu : F ⊆ s.Q i := erase_subset _ _
  obtain ⟨j,hj,he⟩ := swap_coord hx (nondefective hi.1 hi.good _) hy
  have hs : F ⊆ s.Q j := by rw [he]; exact subset_insert _ _
  have hx' : x ∈ s.Q j := by rw [he]; exact mem_insert_self _ _
  have hc : s.Clean m j := by
    refine ⟨hj,fun e => ?_⟩
    rcases mem_union.mp e with h|h
    · exact hf (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨h,hs⟩,
        mem_sdiff.mpr ⟨hx',fun e => miss hi.1 hx (hu e)⟩⟩))
    obtain ⟨T,ht,hj'⟩ := mem_biUnion.mp h
    have hsub := (mem_filter.mp hj').2
    by_cases hm : x ∈ T
    · exact hf (mem_union_left _ (mem_biUnion.mpr ⟨T,ht,hm⟩))
    apply hi.light _ ht
    intro v hv
    have hv' := hsub hv
    rw [he] at hv'
    exact hu ((mem_insert.mp hv').resolve_left fun e => hm (e ▸ hv))
  exact ⟨j,hc,he,agree hc hi hs hu (by omega)⟩

end Sys

end ExactTuza

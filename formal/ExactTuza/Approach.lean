import ExactTuza.Forbid

/-! Two clean blocks must be close: otherwise move one short side entirely outside the other block. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def pack (s : Sys ι V a b) (m : ℕ) (A : Finset V) :=
  s.I.filter fun i => s.Clean m i ∧ s.A i = A

lemma self_pack (hi : s.Clean m i) : i ∈ s.pack m (s.A i) :=
  mem_filter.mpr ⟨hi.1,hi,rfl⟩

lemma closer {F G : Finset V} (hy : y ∈ F ∩ G) (hx : x ∉ G) :
    #(insert x (F.erase y) ∩ G) < #(F ∩ G) := by
  apply card_lt_card
  constructor
  · intro v hv
    obtain ⟨he,hv⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨mem_of_mem_erase ((mem_insert.mp he).resolve_left fun e =>
      hx (e ▸ hv)),hv⟩
  intro h
  have he := (mem_inter.mp (h hy)).1
  rcases mem_insert.mp he with rfl|he
  · exact hx (mem_inter.mp hy).2
  exact notMem_erase _ _ he

lemma Clean.close (hi : s.Clean m i) (hj : s.Clean m j) (hb : b ≤ m)
    (hd : b^2*s.D < m^2) : #(s.A i \ s.A j) ≤ 3*m := by
  by_contra! h
  obtain ⟨k,hk,hm⟩ := exists_min_image (s.pack m (s.A i))
    (fun k => #(s.Q k ∩ s.A j)) ⟨i,self_pack hi⟩
  obtain ⟨_,hc,he⟩ := mem_filter.mp hk
  have hn : j ≠ k := by
    intro e
    rw [← e] at he
    simp [← he] at h
  obtain ⟨y,hy,hy'⟩ := cross_at hj.1 hc.1 hn
  let U := s.banned m ((s.Q k).erase y)
  have hu : #U < 2*m := hc.banned_size hy' hd
  have hs : ¬s.A i \ s.A j ⊆ s.Q k ∪ U := by
    intro hs
    have hh := (card_le_card hs).trans (card_union_le _ _)
    rw [s.width k hc.1] at hh
    omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hs
  obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
  rw [← he] at hx
  have hxB := (mem_union.mp hx).resolve_right fun e => hx' (mem_union_left _ e)
  obtain ⟨l,hl,hl',e⟩ := hc.exchange hy' hxB (fun e => hx' (mem_union_right _ e))
  have hh := hm l (mem_filter.mpr ⟨hl.1,hl,e.trans he⟩)
  rw [hl'] at hh
  exact (closer (mem_inter.mpr ⟨hy',mem_union_left _ hy⟩) hout).not_ge hh

end Sys

end ExactTuza

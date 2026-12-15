import ExactTuza.Complete

/-! Closure under one-point exchanges yields a complete family of short sides and forces every complementary vertex into the large side. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

lemma improves {F : Finset V} (hy : y ∈ F) (hy' : y ∉ T) (hx : x ∈ T) :
    #(insert x (F.erase y) \ T) < #(F \ T) := by
  apply card_lt_card
  constructor
  · intro v hv
    obtain ⟨he,hn⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp he).resolve_left fun e =>
      hn (e ▸ hx)),hn⟩
  intro he
  have h := (mem_sdiff.mp (he (mem_sdiff.mpr ⟨hy,hy'⟩))).1
  rcases mem_insert.mp h with rfl|h
  · exact hy' hx
  exact notMem_erase _ _ h

def Complete (s : Sys ι V a b) :=
  s.sides = s.Y.powersetCard b ∧ ∀ i ∈ s.I, s.B i = s.Y \ s.Q i

theorem rigid (hb : 2 ≤ b) (hl : s.Long m) (hm : b^2 ≤ m) (hd : s.D < m)
    (hi : s.I.Nonempty) (hs : ∀ i ∈ s.I, s.B i ⊆ s.Y) : s.Complete := by
  constructor
  · apply Subset.antisymm
    · intro Q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_powersetCard.mpr ⟨subset_biUnion_of_mem _ hi,s.width i hi⟩
    intro T ht
    obtain ⟨ht,he⟩ := mem_powersetCard.mp ht
    obtain ⟨i,hi',he'⟩ := exists_min_image s.I (fun i => #(s.Q i \ T)) hi
    by_cases h : s.Q i=T
    · exact mem_image.mpr ⟨i,hi',h⟩
    have hu := (s.width i hi').trans he.symm
    obtain ⟨y,hy,hy'⟩ := not_subset.mp (show ¬s.Q i ⊆ T from
      fun e => h (eq_of_subset_of_card_le e hu.ge))
    obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬T ⊆ s.Q i from
      fun e => h (eq_of_subset_of_card_le e hu.le).symm)
    obtain ⟨j,hj,hq⟩ := complete_exchange hb hl hm hd hi' hy (ht hx) hx'
    have h' := he' j hj
    rw [hq] at h'
    exact ((improves hy hy' hx).not_ge h').elim
  intro i hi
  refine Subset.antisymm (fun x hx => mem_sdiff.mpr ⟨hs i hi hx,miss hi hx⟩) ?_
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(s.Q i) by rw [s.width i hi]; omega)
  obtain ⟨j,hj,hq⟩ := complete_exchange hb hl hm hd hi hy hx hx'
  have he : i ≠ j := by
    rintro rfl
    exact hx' (by rw [hq]; exact mem_insert_self _ _)
  obtain ⟨v,hv,hv'⟩ := cross_at hi hj he
  rw [hq] at hv'
  rcases mem_insert.mp hv' with rfl|h
  · exact hv
  exact (miss hi hv (mem_of_mem_erase h)).elim

#print axioms rigid

end Sys

end ExactTuza

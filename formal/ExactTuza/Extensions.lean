import ExactTuza.Stars

/-! Every facet of a row with few defective coordinates has many extensions. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def rare (s : Sys ι V a b) (m : ℕ) :=
  (s.I.filter (fun i => m ≤ #(s.holes i))).biUnion s.Q

lemma rare_size (s : Sys ι V a b) (m : ℕ) : #(s.rare m)*m ≤ b*s.D := by
  let G := s.I.filter fun i => m ≤ #(s.holes i)
  have hs : #(s.rare m) ≤ #G * b :=
    ToleranceClocks.support_bound (fun i hi => s.width_le i (mem_filter.mp hi).1)
  calc
    _ ≤ #G*b*m := Nat.mul_le_mul_right m hs
    _ = b*(#G*m) := by ring
    _ ≤ b*s.D := Nat.mul_le_mul_left _ (marked_count _ _ _)

lemma broad (hl : s.Long m) (hi : i ∈ s.I) (hd : #(s.holes i)<m) :
    15*m ≤ #(s.B i \ s.holes i) := by
  have h := card_sdiff_add_card_inter (s.B i) (s.holes i)
  have ht := card_le_card (show s.B i ∩ s.holes i ⊆ s.holes i from inter_subset_right)
  have hb := hl i hi
  omega

lemma facet_count (hl : s.Long m) (hi : i ∈ s.I) (hd : #(s.holes i)<m) (hy : y ∈ s.Q i) :
    15*m ≤ #(s.star ((s.Q i).erase y)) := by
  let F := (s.Q i).erase y
  have hs : s.B i \ s.holes i ⊆ (s.star F).biUnion (fun j => s.Q j \ F) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    obtain ⟨j,hj,hj'⟩ := swap_coord h1 h2 hy
    have he : x ∉ F := fun e => miss hi h1 (mem_of_mem_erase e)
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,by rw [hj']; exact subset_insert _ _⟩,
      mem_sdiff.mpr ⟨by rw [hj']; exact mem_insert_self _ _,he⟩⟩
  have hu : #((s.star F).biUnion (fun j => s.Q j \ F)) ≤ #(s.star F)*1 := by
    refine ToleranceClocks.support_bound fun j hj => ?_
    rw [card_sdiff_of_subset (mem_filter.mp hj).2,s.width _ (mem_filter.mp hj).1,
      show #F=b-1 from short_face hi hy]
    omega
  rw [mul_one] at hu
  exact (broad hl hi hd).trans ((card_le_card hs).trans hu)

lemma few_bad (hr : y ∉ s.rare m) (hi : i ∈ s.I) (hy : y ∈ s.Q i) : #(s.holes i)<m :=
  lt_of_not_ge fun h => hr (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,hy⟩)

lemma pivot (hs : i ∈ s.star T) (ht : #T<b) :
    ∃ z ∈ s.Q i, T ⊆ (s.Q i).erase z := by
  obtain ⟨hi,he⟩ := mem_filter.mp hs
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (show ¬s.Q i ⊆ T from fun h =>
    ht.not_ge ((s.width _ hi).symm.le.trans (card_le_card h)))
  exact ⟨z,hz,fun _ hx => mem_erase.mpr ⟨fun e => hz' (e ▸ hx),he hx⟩⟩

lemma basic_degree (hb : 2 ≤ b) (hl : s.Long m) (hy : y ∈ s.Y) (hr : y ∉ s.rare m) :
    m ≤ #(s.I.filter fun i => y ∈ s.Q i) := by
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hy
  obtain ⟨z,hz,hz'⟩ := pivot (s:=s) (T:={y}) (i:=i)
    (mem_filter.mpr ⟨hi,singleton_subset_iff.mpr he⟩) (by simp; omega)
  have hs := facet_count hl hi (few_bad hr hi he) hz
  refine (show m ≤ 15*m by omega).trans (hs.trans (card_le_card ?_))
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2 (singleton_subset_iff.mp hz')⟩

end Sys

end ExactTuza

import ExactTuza.Synchronize
import ExactTuza.Extensions

/-! A defect count below m leaves every facet with a clean extension. Consequently every coordinate in the short-side union is available for every one-point exchange. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

lemma d_le_D (hi : i ∈ s.I) : #(s.holes i) ≤ s.D :=
  single_le_sum (f:=fun j => #(s.holes j)) (fun _ _ => Nat.zero_le _) hi

lemma extend_clean (hl : s.Long m) (hd : s.D<m)
    (hi : i ∈ s.I) (hy : y ∈ s.Q i) :
    ∃ j, s.Clean m j ∧ (s.Q i).erase y ⊆ s.Q j := by
  have hn : s.heavy m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    exact hd.not_ge (((mem_filter.mp ht).2.trans (card_filter_le _ _)).trans s.bad_bound)
  have hg := facet_count hl hi ((d_le_D hi).trans_lt hd) hy
  have hs : ¬ s.star ((s.Q i).erase y) ⊆ s.bad := fun h => by
    have he := (hg.trans (card_le_card h)).trans s.bad_bound
    omega
  obtain ⟨j,hj,he⟩ := not_subset.mp hs
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact ⟨j,⟨hj,by simpa [dirty,hn] using he⟩,hj'⟩

lemma clean_covers (hb : 2 ≤ b) (hl : s.Long m) (hm : b^2 ≤ m) (hd : s.D < m)
    (hj : s.Clean m j) : s.Y ⊆ s.A j := by
  have hm' : b ≤ m := by nlinarith
  have hs : b^2*s.D < m^2 := by
    rw [sq m]
    exact (Nat.mul_le_mul_right _ hm).trans_lt (Nat.mul_lt_mul_of_pos_left hd (by omega))
  intro y hy
  obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hy
  obtain ⟨z,hz,hz'⟩ := pivot (s:=s) (T:={y}) (i:=i)
    (mem_filter.mpr ⟨hi,singleton_subset_iff.mpr hq⟩) (by simp; omega)
  obtain ⟨k,hk,ht⟩ := extend_clean hl hd hi hz
  rw [hj.common hk hm' hs hl]
  exact mem_union_right _ (ht (singleton_subset_iff.mp hz'))

lemma complete_exchange (hb : 2 ≤ b) (hl : s.Long m) (hm : b^2 ≤ m) (hd : s.D < m)
    (hi : i ∈ s.I) (hy : y ∈ s.Q i) (hx : x ∈ s.Y) (hne : x ∉ s.Q i) :
    ∃ j ∈ s.I, s.Q j = insert x ((s.Q i).erase y) := by
  obtain ⟨k,hk,ht⟩ := extend_clean hl hd hi hy
  have he : #((s.Q i).erase y)+1=b := by rw [short_face hi hy]; omega
  have hu := clean_covers hb hl hm hd hk hx
  rw [star_block hk.1 hk.good ht he] at hu
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hu
  obtain ⟨hj,h⟩ := mem_filter.mp hj
  exact ⟨j,hj,(eq_of_subset_of_card_le (insert_subset hj' h)
    (by rw [s.width _ hj,card_insert_of_notMem (fun e => hne (mem_of_mem_erase e)),he])).symm⟩

end Sys

end ExactTuza

import CommutingGraph.Caps

/-! If a majority of the rows have index at most two, decompose each exceptional
vertex into two ordinary ones. Both factors then belong to its row. -/
noncomputable section
namespace CommutingGraph
open Set Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

namespace Rows
variable (R : Rows H) [Fintype H]

lemma product {x y : H} (hx : x ∉ R.high) (hy : y ∉ R.high) (h : x*y ∈ R.high) :
    R.rank (x*y) = 4 ∧ x ∈ R.C (x*y) ∧ x ≠ 1 ∧ x ≠ x*y := by
  have hx' : x ≠ 1 := by rintro rfl;simp [hy] at h
  have hy' : y ≠ 1 := by rintro rfl;simp [hx] at h
  have hxy : x ≠ x*y := by simpa using hy'
  have ex : (R.C x).index = 2 := (R.low hx' hx).1
  have ey : (R.C y).index = 2 := (R.low hy' hy).1
  have eh : 2 < (R.C (x*y)).index := R.mem_high.mp h
  have lo := R.mul_le x y
  have he : (R.C x ⊓ R.C y).index = 4 := by
    have hd := index_dvd_of_le (inf_le_left : R.C x ⊓ R.C y ≤ R.C x)
    have hu : (R.C x ⊓ R.C y).index ≤ 2*2 := by
      simpa only [ex,ey] using (index_inf_le (H:=R.C x) (K:=R.C y))
    rw [ex] at hd
    have := index_antitone lo
    omega
  have hi := relIndex_mul_index lo
  rw [he] at hi
  have hi' : (R.C x ⊓ R.C y).relIndex (R.C (x*y)) = 1 := by
    have hl := Nat.mul_le_mul_left ((R.C x ⊓ R.C y).relIndex (R.C (x*y)))
      (show 3 ≤ (R.C (x*y)).index from eh)
    rw [hi] at hl
    by_contra! hne
    have hz : (R.C x ⊓ R.C y).relIndex (R.C (x*y)) = 0 := by omega
    rw [hz,zero_mul] at hi;contradiction
  rw [hi',one_mul] at hi
  have hm := relIndex_eq_one.mp hi' (R.loop (x*y))
  have hxy' : x*y ∈ R.C y := hm.2
  exact ⟨hi,lo ⟨R.loop x,(R.C y).mul_mem_cancel_right (R.loop y) |>.mp hxy'⟩,hx',hxy⟩

def possible (z : H) :=
  (Finset.univ : Finset H) \ (R.high ∪ R.high.image (fun y => z*y⁻¹))

lemma many (z : H) : Fintype.card H ≤ (R.possible z).card + 2*R.high.card := by
  have he := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (R.high ∪ R.high.image (fun y => z*y⁻¹)))
  have hl := Finset.card_union_le R.high (R.high.image (fun y => z*y⁻¹))
  have hh : (R.high.image (fun y => z*y⁻¹)).card ≤ R.high.card := Finset.card_image_le
  rw [Finset.card_univ] at he
  unfold possible
  omega

lemma in_row {z x : H} (hz : z ∈ R.high) (hx : x ∈ R.possible z) :
    R.rank z = 4 ∧ x ∈ ((R.neighbors z).erase z).erase 1 := by
  rw [possible,Finset.mem_sdiff,Finset.mem_union] at hx
  have he : x*(x⁻¹*z) = z := by simp
  have hy : x⁻¹*z ∉ R.high := by
    intro h
    exact hx.2 (.inr (Finset.mem_image.mpr ⟨_,h,by simp⟩))
  have hv := R.product (fun h => hx.2 (.inl h)) hy (by rwa [he])
  rw [he] at hv
  exact ⟨hv.1,by simp [hv.2.1,hv.2.2.1,hv.2.2.2]⟩

lemma half (h : 8*R.walk = (Fintype.card H:ℤ)^4) :
    Fintype.card H ≤ 2*R.high.card := by
  by_contra! hl
  have hh : ∀ z ∈ R.high, R.rank z = 4 := by
    intro z hz
    have he := R.many z
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (R.possible z).card by omega)
    exact (R.in_row hz hx).1
  obtain ⟨z,hz⟩ := R.nontrivial_high h
  have hn := mem_bulk.mp (R.high_sub hz)
  have he := R.rank_deg z
  rw [hh z hz] at he
  have hs := R.four_cap h hh
  have hc := R.many z
  have hm := Finset.card_le_card (show R.possible z ⊆ ((R.neighbors z).erase z).erase 1
    from fun _ hx => (R.in_row hz hx).2)
  rw [Finset.card_erase_of_mem (by simp [Ne.symm hn]),
    Finset.card_erase_of_mem (by simp [R.loop z]),R.count_neighbors] at hm
  omega

lemma size_cap (h : 8*R.walk = (Fintype.card H:ℤ)^4) : Fintype.card H ≤ 14 := by
  have := R.half h
  have := R.high_cap h
  omega

end Rows

end CommutingGraph

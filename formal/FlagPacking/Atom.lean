import FlagPacking.Threshold

/-! Every right translate of the first cell is an atom of both translate families. -/
namespace FlagPacking
open NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}
variable [Nonempty I] [Nonempty J] [Nonempty K]

omit [Nonempty I] [Nonempty K] in
lemma core (H : UniqueTriple x y z) (ht : Packed G I J K)
    {g h : G} {j : J} {k : K} (e : z k * g = y j * h) :
    q x y z h = p x z g + (cell x (z k * g) ∩ bag x z 1).card := by
  have f := card_union_add_card_inter (bag x z g ∩ bag x z 1) (bag x y h ∩ bag x z 1)
  have eu : bag x z g ∩ bag x z 1 ∪ bag x y h ∩ bag x z 1 = bag x z 1 := by
    rw [← union_inter_distrib_right,cover H ht e,univ_inter]
  have ei : bag x z g ∩ bag x z 1 ∩ (bag x y h ∩ bag x z 1) =
      cell x (z k * g) ∩ bag x z 1 := by
    rw [← overlap H _ _ _ _ e]
    ext w
    simp only [mem_inter]
    tauto
  rw [eu,ei] at f
  have d := card_sdiff_add_card_inter (bag x z 1) (bag x z g)
  rw [reverse_diff H, inter_comm] at d
  unfold q
  omega

omit [Fintype G] [Fintype J] [Fintype K] [Nonempty I] in
lemma cell_size (H : UniqueTriple x y z) (t : G) : (cell x t).card = card I := by
  obtain ⟨k⟩ := ‹Nonempty K›
  simpa only [mul_inv_cancel_left] using size_cell H ((z k)⁻¹*t) k

lemma atom_base (H : UniqueTriple x y z) (ht : MinimalOrbit J x z)
    (t : G) {w : G} (hw : w ∈ cell x t) (hd : w ∈ bag x z 1) :
    cell x t ⊆ bag x z 1 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨k⟩ := ‹Nonempty K›
  let g := (z k)⁻¹*t
  let h := (y j)⁻¹*t
  have e : z k * g = t := mul_inv_cancel_left _ _
  have f : y j * h = t := mul_inv_cancel_left _ _
  have eq := core H ht.packed (e.trans f.symm)
  rw [e] at eq
  obtain ⟨hp,hq⟩ := integral H ht
  have d := hq h
  rw [eq,Nat.dvd_add_right (hp g)] at d
  have b := Nat.le_of_dvd (card_pos.mpr ⟨w,mem_inter.mpr ⟨hw,hd⟩⟩) d
  rw [← cell_size H t] at b
  exact (eq_of_subset_of_card_le inter_subset_left b).symm.subset.trans inter_subset_right

omit [Fintype G] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma right_cell (w t g : G) : w ∈ cell x t ↔ w*g ∈ cell x (t*g) := by
  simp [← mul_assoc]

omit [Fintype G] [Fintype J] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma right_bag (w t g : G) : w ∈ bag x z t ↔ w*g ∈ bag x z (t*g) := by
  simp [← mul_assoc]

lemma atom (H : UniqueTriple x y z) (ht : MinimalOrbit J x z)
    {t g w : G} (hw : w ∈ cell x t) (hd : w ∈ bag x z g) :
    cell x t ⊆ bag x z g := by
  have d := (right_bag w g g⁻¹).mp hd
  rw [mul_inv_cancel] at d
  have a := atom_base H ht _ ((right_cell w t g⁻¹).mp hw) d
  intro s hs
  apply (right_bag s g g⁻¹).mpr
  rw [mul_inv_cancel]
  exact a ((right_cell s t g⁻¹).mp hs)

lemma partition (H : UniqueTriple x y z) (ht : Sharp G I J K)
    {t r w : G} (hw : w ∈ cell x t) (hr : w ∈ cell x r) :
    cell x t = cell x r := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨k⟩ := ‹Nonempty K›
  have e : z k * ((z k)⁻¹*r) = r := mul_inv_cancel_left _ _
  have f : y j * ((y j)⁻¹*r) = r := mul_inv_cancel_left _ _
  have h := overlap H _ _ _ _ (e.trans f.symm)
  rw [e] at h
  apply eq_of_subset_of_card_le _ (by rw [cell_size H,cell_size H])
  rw [← h] at hr ⊢
  exact subset_inter (atom H (minimal H ht) hw (mem_inter.mp hr).1)
    (atom (flip H) (minimal (flip H) ht.flip) hw (mem_inter.mp hr).2)

lemma partition_of_orbit (H : UniqueTriple x y z) (ht : MinimalOrbit J x z)
    (j j' : J) (diff : j ≠ j')
    {t r w : G} (hw : w ∈ cell x t) (hr : w ∈ cell x r) :
    cell x t = cell x r := by
  obtain ⟨k⟩ := ‹Nonempty K›
  let h := (y j)⁻¹*r
  let g := (z k)⁻¹*r
  let g' := (z k)⁻¹*(y j'*h)
  have e : z k * g = r := mul_inv_cancel_left _ _
  have f : y j * h = r := mul_inv_cancel_left _ _
  have e' : z k * g' = y j' * h := mul_inv_cancel_left _ _
  have h₀ := overlap H _ _ _ _ (e.trans f.symm)
  rw [e] at h₀
  have out : w ∉ bag x z g' := by
    intro c
    obtain ⟨i,k',hi⟩ := in_bag.mp c
    obtain ⟨i',hi'⟩ := in_cell.mp hr
    rw [← f] at hi'
    exact diff (edge H g' h j' k e' (hi.trans hi'.symm)).2.1
  apply eq_of_subset_of_card_le _ (by rw [cell_size H,cell_size H])
  rw [← h₀] at hr ⊢
  apply subset_inter (atom H ht hw (mem_inter.mp hr).1)
  intro v hv
  have c : v ∈ bag x z g' ∪ bag x y h := (cover H ht.packed e').symm.subset (mem_univ _)
  exact (mem_union.mp c).resolve_left (fun u => out (atom H ht hv u hw))

end FlagPacking

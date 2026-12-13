import LocalTriple.Rectangle
import LocalTriple.Chart

/-! # A subgroup of relative index two cuts the chart into two pieces -/
namespace LocalTriple
open Subgroup ClassThree
variable {G : Type*} [Group G] (A B C D : Subgroup G)

private lemma two_diff (ha : A.relIndex C = 2) {g h : G}
    (cg : g ∈ C) (ch : h ∈ C) (ag : g ∉ A) (ah : h ∉ A) : g * h⁻¹ ∈ A := by
  obtain ⟨a,_,_,H⟩ := relIndex_eq_two_iff_exists_notMem_and.mp ha
  simpa using A.mul_mem ((H g cg).resolve_right ag) (A.inv_mem ((H h ch).resolve_right ah))

lemma two_slice (ha : A.relIndex C = 2) (proper : ¬ foot C D ⊆ foot A D)
    {g : G} (cg : g ∈ C) :
    (QuotientGroup.mk g : G ⧸ D) ∈ foot A D ↔ g ∈ A := by
  refine ⟨fun h => ?_, fun h => ⟨g,h,rfl⟩⟩
  by_contra ag
  apply proper
  rintro _ ⟨v,cv,rfl⟩
  by_cases av : v ∈ A
  · exact ⟨v,av,rfl⟩
  have e := (foot_mem (two_diff A C ha cv cg av ag)).mpr h
  change (QuotientGroup.mk (v * g⁻¹ * g) : G ⧸ D) ∈ foot A D at e
  simpa using e

lemma slice_flip (ha : A.relIndex C = 2) (proper : ¬ foot C D ⊆ foot A D)
    {z : G} (cz : z ∈ C) (az : z ∉ A) (x : G ⧸ D) (hx : x ∈ foot C D) :
    (MulAction.toPerm z) x ∈ foot A D ↔ x ∉ foot A D := by
  obtain ⟨g,cg,rfl⟩ := hx
  change (QuotientGroup.mk (z*g) : G ⧸ D) ∈ foot A D ↔ _
  rw [two_slice A C D ha proper (C.mul_mem cz cg),two_slice A C D ha proper cg]
  refine ⟨fun h ag => az (by simpa using A.mul_mem h (A.inv_mem ag)),fun ag => ?_⟩
  simpa using two_diff A C ha cz (C.inv_mem cg) az (by simpa)

variable [Finite G]

theorem cover : (foot C D).ncard ≤ B.relIndex C * (foot C D ∩ foot B D).ncard := by
  have sub : foot (B ⊓ C) D ⊆ foot C D ∩ foot B D :=
    Set.subset_inter (foot_mono inf_le_right D) (foot_mono inf_le_left D)
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α := (C ⊓ D : Subgroup G)))
  rw [footprint, mul_assoc]
  have eq := footprint C B
  rw [foot_index, inf_comm C B] at eq
  rw [←eq]
  apply Nat.mul_le_mul_left
  rw [←footprint (B ⊓ C) D]
  exact Nat.mul_le_mul (Set.ncard_le_ncard sub) (mono (inf_le_inf_right _ inf_le_right))

theorem sliced (ha : A.relIndex C = 2)
    (hb : B.relIndex C = 2 ∨ (Nat.card C ≤ 6 ∧ B.relIndex C ≤ 3)) : Ing A B C D := by
  by_cases h : B ⊓ C ≤ A ⊓ C
  · exact swap _ _ _ _ (cmp _ _ _ _ h)
  obtain ⟨z,bz,az⟩ := Set.not_subset.mp (show ¬ ((B ⊓ C : Subgroup G) : Set G) ⊆ A from
    fun le => h (le_inf le inf_le_right))
  apply of_chart
  by_cases p : foot C D ⊆ foot A D
  · rw [mul_comm]
    exact Nat.mul_le_mul (Set.ncard_le_ncard p) (Set.ncard_le_ncard (foot_mono inf_le_right D))
  have hu := bisect (F:=foot C D) (U:=foot A D) (MulAction.toPerm z)
    (fun _ => foot_mem bz.2) (slice_flip A C D ha p bz.2 az)
  have hv := bisect (F:=foot C D ∩ foot B D) (U:=foot A D) (MulAction.toPerm z)
    (fun _ => and_congr (foot_mem bz.2) (foot_mem bz.1))
    (fun x hx => slice_flip A C D ha p bz.2 az x hx.1)
  have le : foot (A ⊓ B) D ⊆ foot A D ∩ foot B D :=
    Set.subset_inter (foot_mono inf_le_left D) (foot_mono inf_le_right D)
  apply (Nat.mul_le_mul_right _ (Set.ncard_le_ncard le)).trans
  apply rectangle hu hv
  have hh := cover B C D
  obtain eq|⟨hc,hb⟩ := hb
  · rw [eq] at hh;omega
  have weak := hh.trans (Nat.mul_le_mul_right _ hb)
  have small := (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := (C ⊓ D : Subgroup G)))).trans
    ((footprint C D).trans_le hc)
  omega

end LocalTriple

import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Counting lemmas for character descent -/
namespace ClassThree
open Subgroup
variable {G H : Type*} [Group G] [Group H]

instance finite_hom [Finite G] [Finite H] : Finite (G →* H) :=
  Finite.of_injective (fun f : G →* H => ⇑f) DFunLike.coe_injective

theorem split (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]

lemma subcard [Finite G] (U : Subgroup G) : Nat.card U ≤ Nat.card G := by
  exact Nat.le_of_dvd Nat.card_pos U.card_subgroup_dvd_card

lemma mono [Finite G] {U V : Subgroup G} (h : U ≤ V) : Nat.card U ≤ Nat.card V :=
  Nat.le_of_dvd Nat.card_pos (card_dvd_of_le h)

lemma within (A B : Subgroup G) :
    Nat.card (A.subgroupOf B) = Nat.card (A ⊓ B : Subgroup G) := by
  rw [← subgroupOf_map_subtype, card_map_of_injective B.subtype_injective]

lemma within_of_le {A B : Subgroup G} (h : A ≤ B) : Nat.card (A.subgroupOf B) = Nat.card A := by
  rw [within, inf_eq_left.mpr h]

lemma image_card {A B : Subgroup G} [A.Normal] (h : A ≤ B) :
    Nat.card (B.map (QuotientGroup.mk' A)) * Nat.card A = Nat.card B := by
  let f := (QuotientGroup.mk' A).comp B.subtype
  have hf : f.range = B.map (QuotientGroup.mk' A) := by
    simp [f, MonoidHom.range_comp]
  have hk : f.ker = A.subgroupOf B := by
    ext x
    simp only [MonoidHom.mem_ker,f,MonoidHom.comp_apply,QuotientGroup.eq_one_iff,
      QuotientGroup.mk'_apply,mem_subgroupOf,coe_subtype]
  rw [split f,hf,hk,within_of_le h]

lemma inter_card (A B : Subgroup G) [B.Normal] :
    Nat.card (A ⊔ B : Subgroup G) * Nat.card (A ⊓ B : Subgroup G) =
      Nat.card A * Nat.card B := by
  have hi : (A ⊔ B).map (QuotientGroup.mk' B) = A.map (QuotientGroup.mk' B) := by
    simp [Subgroup.map_sup]
  have h := image_card (show B ≤ A ⊔ B from le_sup_right)
  rw [hi] at h
  let f := (QuotientGroup.mk' B).comp A.subtype
  have hf : f.range = A.map (QuotientGroup.mk' B) := by
    simp [f, MonoidHom.range_comp]
  have hk : f.ker = B.subgroupOf A := by
    ext x
    simp only [MonoidHom.mem_ker,f,MonoidHom.comp_apply,QuotientGroup.eq_one_iff,
      QuotientGroup.mk'_apply,mem_subgroupOf,coe_subtype]
  rw [← h,split f,hf,hk,within,inf_comm B]
  ring

end ClassThree

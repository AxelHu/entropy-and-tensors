import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.CommutingProbability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Logarithmic lengths, relative centralizers and the lattice inequality. -/
noncomputable section
namespace GroupCompression
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G H : Type*} [Group G] [Group H]

def len (A : Type*) := Real.log (Nat.card A : ℝ)

lemma pos (A : Type*) [Finite A] [Nonempty A] : 0 < (Nat.card A : ℝ) := by
  exact_mod_cast Nat.card_pos (α := A)

lemma length_pos (A : Type*) [Finite A] [Nonempty A] : 0 ≤ len A :=
  Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := A))

@[simp] lemma len_top : len (⊤ : Subgroup G) = len G := by simp [len]
@[simp] lemma len_bot : len (⊥ : Subgroup G) = 0 := by simp [len]

lemma len_le [Finite G] {A B : Subgroup G} (h : A ≤ B) : len A ≤ len B :=
  Real.log_le_log (pos A) (by exact_mod_cast Nat.le_of_dvd Nat.card_pos (card_dvd_of_le h))

lemma len_subgroup [Finite G] (A : Subgroup G) : len A ≤ len G :=
  len_top (G := G) ▸ len_le (show A ≤ ⊤ from le_top)

lemma len_map (A : Subgroup G) {f : G →* H} (hf : Function.Injective f) :
    len (A.map f) = len A := by rw [len, card_map_of_injective hf]; rfl

lemma len_split (f : G →* H) [Finite G] :
    len G = len f.range + len f.ker := by
  haveI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have h : Nat.card G = Nat.card f.range * Nat.card f.ker := by
    rw [card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (quotientKerEquivRange f).toEquiv]
  rw [len,h,Nat.cast_mul, Real.log_mul (pos _).ne' (pos _).ne']; rfl

lemma len_within (A B : Subgroup G) :
    len (A.subgroupOf B) = len (A ⊓ B : Subgroup G) := by
  rw [← subgroupOf_map_subtype, len_map _ B.subtype_injective]

lemma len_image [Finite G] {A B : Subgroup G} [A.Normal] (h : A ≤ B) :
    len (B.map (mk' A)) + len A = len B := by
  let f := (mk' A).comp B.subtype
  have hf : f.range = B.map (mk' A) := by simp [f, MonoidHom.range_comp]
  have hk : f.ker = A.subgroupOf B := by
    ext x
    simp only [MonoidHom.mem_ker,f,MonoidHom.comp_apply,QuotientGroup.eq_one_iff,
      QuotientGroup.mk'_apply,mem_subgroupOf,coe_subtype]
  rw [len_split f,hf,hk,len_within,inf_eq_left.mpr h]

lemma len_rel [Finite G] {A B : Subgroup G} (h : A ≤ B) :
    Real.log (A.relIndex B : ℝ) = len B - len A := by
  have hc : Nat.card A * A.relIndex B = Nat.card B := by
    have e : Nat.card (A.subgroupOf B) = Nat.card A := by
      rw [← card_map_of_injective (K := A.subgroupOf B) B.subtype_injective,
          subgroupOf_map_subtype, inf_eq_left.mpr h]
    exact e ▸ (A.subgroupOf B).card_mul_index
  have hi : 0 < A.relIndex B := Nat.pos_of_ne_zero (by
    intro he
    rw [he, mul_zero] at hc
    exact Nat.card_pos.ne' hc.symm)
  rw [eq_sub_iff_add_eq,add_comm,len,len,← Real.log_mul (pos _).ne'
    (by exact_mod_cast hi.ne'),← Nat.cast_mul,hc]

lemma join_bound [Finite G] {A B J : Subgroup G} (a : A ≤ J) (b : B ≤ J) :
    len A + len B ≤ len J + len (A ⊓ B : Subgroup G) := by
  have hi : ∀ U : Subgroup G, 0 < (U.relIndex J : ℝ) := fun U => by
    unfold relIndex
    exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := U.subgroupOf J))
  have h := Real.log_le_log (hi (A ⊓ B)) (show (((A ⊓ B : Subgroup G).relIndex J) : ℝ) ≤
    (A.relIndex J : ℝ) * (B.relIndex J : ℝ) by exact_mod_cast Subgroup.relIndex_inf_le)
  rw [Real.log_mul (hi A).ne' (hi B).ne', len_rel (inf_le_left.trans a), len_rel a, len_rel b] at h
  linarith

end GroupCompression

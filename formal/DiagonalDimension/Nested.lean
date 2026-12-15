import DiagonalDimension.ProjectionRate
import DiagonalDimension.Submodular

/-! Canonical nested minimizing sets; a coordinate need only be coded until its first exit. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I)

def drift := D.R S - ∑ i ∈ S, D.chi i

omit [Fintype I] in
lemma drift_submodular (T : Finset I) :
    D.drift (S ∪ T) + D.drift (S ∩ T) ≤ D.drift S + D.drift T := by
  unfold drift
  linarith only [D.R_submodular S T,sum_union_inter (s₁:=S) (s₂:=T) (f:=D.chi)]

omit [Fintype I] in
def Champ (T : Finset I) := T ⊆ S ∧ ∀ U ⊆ S, D.drift T ≤ D.drift U

def contenders := S.powerset.filter (D.Champ S)

omit [Fintype I] in
lemma contender_iff (T : Finset I) : T ∈ D.contenders S ↔ D.Champ S T := by
  simp only [contenders,mem_filter,mem_powerset]
  exact and_iff_right_of_imp fun h => h.1

omit [Fintype I] in
lemma contenders_nonempty : (D.contenders S).Nonempty := by
  obtain ⟨T,hT,he⟩ := exists_min_image S.powerset D.drift ⟨∅,by simp⟩
  exact ⟨T,(D.contender_iff S T).mpr ⟨mem_powerset.mp hT,fun U hU => he U (mem_powerset.mpr hU)⟩⟩

def core := (exists_min_image _ card (D.contenders_nonempty S)).choose

omit [Fintype I] in
lemma core_champ : D.Champ S (D.core S) :=
  (D.contender_iff S _).mp (exists_min_image _ card (D.contenders_nonempty S)).choose_spec.1

omit [Fintype I] in
lemma core_sub : D.core S ⊆ S := (D.core_champ S).1

omit [Fintype I] in
lemma core_le {T : Finset I} (h : S ⊆ T) {Y : Finset I} (hy : D.Champ T Y) :
    D.core S ⊆ Y := by
  let X := D.core S
  have hX := D.core_champ S
  have hu := hy.2 (X∪Y) (union_subset (hX.1.trans h) hy.1)
  have hf : D.Champ S (X ∩ Y) := by
    refine ⟨inter_subset_left.trans hX.1,fun U hU => ?_⟩
    have h₁ : D.drift X ≤ D.drift U := hX.2 U hU
    linarith only [D.drift_submodular X Y,h₁,hu]
  have ha : X.card ≤ (X∩Y).card :=
    (exists_min_image _ card (D.contenders_nonempty S)).choose_spec.2 _
      ((D.contender_iff S _).mpr hf)
  have he : X∩Y=X := eq_of_subset_of_card_le inter_subset_left ha
  exact inter_eq_left.mp he

omit [Fintype I] in
lemma core_nested : Monotone D.core := fun _ _ h => D.core_le _ h (D.core_champ _)

lemma core_rate (sep : D.Separate) :
    D.s S = D.R (D.core S) + ∑ i ∈ S \ D.core S, D.chi i := by
  obtain ⟨T,ht,he⟩ := D.exact_cut S sep
  refine (D.s_cut _ _).antisymm ?_
  have hf := (D.core_champ S).2 T ht
  unfold drift at hf
  linarith only [he,hf,sum_sdiff ht (f:=D.chi),sum_sdiff (D.core_sub S) (f:=D.chi)]

end DIFS

end DiagonalDimension

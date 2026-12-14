import CommutingGraph.Defect

/-! Subgroup restrictions in both endpoints. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

def raw (N A B : Subgroup H) := ∑ x ∈ cells A, errorRow N B x

def normed (N A B : Subgroup H) := raw N A B / size B / size A

lemma raw_comm (N A B : Subgroup H) : raw N A B = raw N B A := by
  unfold raw errorRow
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => error_comm N x y

lemma raw_nonneg (N A B : Subgroup H) : 0 ≤ raw N A B :=
  Finset.sum_nonneg fun _ _ => errorRow_nonneg _ _ _

lemma raw_pos (N A B : Subgroup H) (hn : N ≠ ⊥) : 0 < raw N A B :=
  Finset.sum_pos' (fun _ _ => errorRow_nonneg _ _ _)
    ⟨1,cells_mem.mpr (one_mem A),row_strict N B hn⟩

lemma raw_mono_left (N B : Subgroup H) {A C : Subgroup H} (h : A ≤ C) :
    raw N A B ≤ raw N C B :=
  Finset.sum_le_sum_of_subset_of_nonneg (cells_mono h)
    (fun _ _ _ => errorRow_nonneg _ _ _)

lemma raw_mono (N : Subgroup H) {A B C D : Subgroup H} (ha : A ≤ C) (hb : B ≤ D) :
    raw N A B ≤ raw N C D := by
  refine (raw_mono_left N B ha).trans ?_
  rw [raw_comm N C B,raw_comm N C D]
  exact raw_mono_left _ _ hb

lemma normed_comm (N A B : Subgroup H) : normed N A B = normed N B A := by
  rw [normed,normed,raw_comm,div_right_comm]

lemma normed_mono_right (N A : Subgroup H) {B D : Subgroup H} (h : B ≤ D) :
    normed N A D ≤ normed N A B := by
  unfold normed raw
  apply div_le_div_of_nonneg_right _ (size_pos A).le
  simp only [div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => by simpa only [div_eq_mul_inv] using row_antitone N h x

theorem normed_antitone (N : Subgroup H) {A B C D : Subgroup H} (ha : A ≤ C) (hb : B ≤ D) :
    normed N C D ≤ normed N A B := by
  refine (normed_mono_right N C hb).trans ?_
  rw [normed_comm N C B,normed_comm N A B]
  exact normed_mono_right _ _ ha

end CommutingGraph

import CommutingGraph.Orbit

/-! Single-edge defect. Restriction to a subgroup increases the normalized
defect but decreases the unnormalized sum. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

def errorAt (N : Subgroup H) (z : H) : ℝ :=
  (if z = 1 then 1 else 0) - if z ∈ N then (size N)⁻¹ else 0

def errorRow (N A : Subgroup H) (x : H) : ℝ :=
  ∑ y ∈ cells A, errorAt N ⁅x,y⁆

def slack (N A : Subgroup H) (x : H) : ℝ :=
  1 - ((rowSet A x ∩ cells N).card:ℝ)*(size N)⁻¹

lemma error_comm (N : Subgroup H) (x y : H) :
    errorAt N ⁅x,y⁆ = errorAt N ⁅y,x⁆ := by
  rw [←commutatorElement_inv x y]
  simp only [errorAt,inv_eq_one,Subgroup.inv_mem_iff]

lemma row_exact (N A : Subgroup H) (x : H) :
    errorRow N A x = (fixedRow A x).card * slack N A x := by
  rw [errorRow,push_row]
  congr 1
  unfold errorAt slack
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (row_one A x)]
  congr 1
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have h : ((rowSet A x).filter fun z => z ∈ N) = rowSet A x ∩ cells N := by
    ext;simp
  rw [h]

lemma slack_nonneg (N A : Subgroup H) (x : H) : 0 ≤ slack N A x := by
  have he : ((rowSet A x ∩ cells N).card:ℝ) ≤ size N :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  rw [slack,sub_nonneg,← div_eq_mul_inv]
  exact (div_le_one (size_pos N)).mpr he

lemma errorRow_nonneg (N A : Subgroup H) (x : H) : 0 ≤ errorRow N A x := by
  rw [row_exact]
  exact mul_nonneg (by positivity) (slack_nonneg _ _ _)

lemma errorRow_zero {N A : Subgroup H} {x : H} (h : cells N ⊆ rowSet A x) :
    errorRow N A x = 0 := by
  rw [row_exact,slack,Finset.inter_eq_right.mpr h]
  change _ * (1 - size N * (size N)⁻¹) = 0
  rw [mul_inv_cancel₀ (size_pos _).ne',sub_self,mul_zero]

lemma row_normalized (N A : Subgroup H) (x : H) :
    errorRow N A x / size A = slack N A x / (rowSet A x).card := by
  rw [row_exact,row_size]
  have hf : (0:ℝ) < (fixedRow A x).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,fixed_one _ _⟩)
  rw [mul_div_mul_left _ _ hf.ne']

lemma row_antitone (N : Subgroup H) {A B : Subgroup H} (h : A ≤ B) (x : H) :
    errorRow N B x / size B ≤ errorRow N A x / size A := by
  rw [row_normalized,row_normalized]
  have hl := row_mono h x
  have he : slack N B x ≤ slack N A x := by
    apply sub_le_sub_left _ 1
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (size_pos N).le)
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter hl (Finset.Subset.refl _)))
  exact div_le_div₀ (slack_nonneg _ _ _) he
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,row_one _ _⟩))
    (Nat.cast_le.mpr (Finset.card_le_card hl))

lemma row_strict (N A : Subgroup H) (hn : N ≠ ⊥) : 0 < errorRow N A 1 := by
  have hc : (1:ℝ) < size N := by
    rw [size,cells_card,Nat.one_lt_cast]
    exact lt_of_not_ge (fun h => hn ((Subgroup.card_le_one_iff_eq_bot _).mp h))
  have he : errorRow N A 1 = size A * (1-(size N)⁻¹) := by
    simp [errorRow,errorAt,commutatorElement_def,Finset.sum_const,nsmul_eq_mul,size,mul_sub]
  rw [he]
  exact mul_pos (size_pos A) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hc))

end CommutingGraph

import ExtremeBalls.Fan

/-! For each omitted tip there is a direction improving all remaining tips. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {V : Type} [DecidableEq V] [Fintype V] {I : Finset V}

def turn (I : Finset V) : Fan I → Space V
  | none => ray Iᶜ
  | some j => ray Iᶜ - ((↑(#Iᶜ):ℝ)+1) • axis j.val

lemma turn_zero {i : V} (h : i ∈ I) (j : Fan I) :
    ⟪axis i,turn I j⟫ = 0 := by
  cases j with
  | none => simp [turn,h]
  | some j =>
    have he : i ≠ j.val := by rintro rfl; exact mem_compl.mp j.property h
    simp [turn,inner_sub_right,real_inner_smul_right,he,h]

lemma turn_flat (I : Finset V) (j : Fan I) :
    ⟪ray I,turn I j⟫ = 0 := by
  rw [ray_left]
  exact sum_eq_zero fun _ h => turn_zero h j

lemma turn_pos (j k : Fan I) (he : k ≠ j) :
    0 < ⟪tip I k,turn I j⟫ := by
  cases j with
  | none =>
    cases k with
    | none => exact (he rfl).elim
    | some k => rw [tip,turn,axis_ray,if_pos k.property]; exact one_pos
  | some j =>
    cases k with
    | none =>
      rw [turn,tip,real_inner_smul_left,inner_sub_right,real_inner_smul_right,
        ray_pair,ray_axis,if_pos j.property]
      nlinarith [back_pos (show Iᶜ.Nonempty from ⟨_,j.property⟩)]
    | some k =>
      have h : k.val ≠ j.val := fun e => he (congrArg some (Subtype.ext e))
      rw [turn,tip,inner_sub_right,real_inner_smul_right,axis_ray,if_pos k.property,
        axis_pair,if_neg h]
      norm_num

end ExtremeBalls

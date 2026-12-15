import ExtremeBalls.Frame

/-! An explicit simplex in the complementary coordinate space. Regularity is not needed. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {V : Type} [DecidableEq V] [Fintype V]

abbrev Fan (I : Finset V) := Option ↥Iᶜ

def back (I : Finset V) : ℝ := (Real.sqrt (↑(#Iᶜ):ℝ))⁻¹

def tip (I : Finset V) : Fan I → Space V
  | none => (-back I) • ray Iᶜ
  | some j => axis j.val

variable {I : Finset V}

lemma back_pos (hi : Iᶜ.Nonempty) : 0 < back I := by
  have h := card_pos.mpr hi
  unfold back
  positivity

lemma back_le (hi : Iᶜ.Nonempty) : back I ≤ 1 := by
  have hn : (1:ℝ) ≤ ↑(#Iᶜ) := by exact_mod_cast card_pos.mpr hi
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn)

lemma tip_norm (hi : Iᶜ.Nonempty) (j : Fan I) : ⟪tip I j,tip I j⟫ = 1 := by
  cases j with
  | some j => rw [tip,axis_pair,if_pos rfl]
  | none =>
    have h := card_pos.mpr hi
    have he := Real.sq_sqrt (show 0 ≤ (↑(#Iᶜ):ℝ) by positivity)
    have ht : 0 < Real.sqrt (↑(#Iᶜ):ℝ) := by positivity
    simp only [tip,real_inner_smul_left,real_inner_smul_right,ray_pair,back]
    field_simp
    linarith

lemma tip_axis (j : Fan I) {i : V} (hi : i ∈ I) : ⟪tip I j,axis i⟫ = 0 := by
  cases j with
  | some j =>
    have he : j.val ≠ i := by rintro e; exact mem_compl.mp j.property (e ▸ hi)
    simp [tip,he]
  | none => simp [tip,real_inner_smul_left,hi]

@[simp] lemma tip_ray (I : Finset V) (j : Fan I) : ⟪tip I j,ray I⟫ = 0 := by
  rw [ray_right]
  exact sum_eq_zero fun _ h => tip_axis j h

@[simp] lemma ray_tip (I : Finset V) (j : Fan I) : ⟪ray I,tip I j⟫ = 0 := by
  rw [real_inner_comm,tip_ray]

lemma tip_coord_lower (j : Fan I) {i : V} (hi : i ∉ I) : -1 ≤ ⟪tip I j,axis i⟫ := by
  cases j with
  | some j => simp [tip]; split <;> norm_num
  | none =>
    rw [tip,real_inner_smul_left,ray_axis,if_pos (mem_compl.mpr hi),mul_one]
    exact neg_le_neg (back_le ⟨i,mem_compl.mpr hi⟩)

end ExtremeBalls

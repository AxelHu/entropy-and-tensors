import ExtremeBalls.Cloud

/-! Every private point is strictly interior to all the other selected balls. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {V : Type} [DecidableEq V] [Fintype V] {n : ℕ}
namespace Scale
variable (s : Scale n) {I J : Finset V} {i : V}

lemma coord_hit (j : Fan I) (hi : i ∈ I) :
    ⟪s.point I j,axis i⟫ = -s.a := by
  rw [point,inner_add_left,real_inner_smul_left,real_inner_smul_left,tip_axis j hi,
    ray_axis,if_pos hi]
  ring

lemma coord_out (j : Fan I) (hi : i ∉ I) :
    -s.a < ⟪s.point I j,axis i⟫ := by
  rw [point,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    ray_axis,if_neg hi]
  nlinarith [s.ap,mul_le_mul_of_nonneg_left (tip_coord_lower j hi) s.ap.le]

lemma cross_inner (hi : #I=n) (hj : #J=n) (hne : J ≠ I) (j : Fan I) :
    ⟪s.point I j,s.centre I⟫ < ⟪s.point I j,s.centre J⟫ := by
  rw [centre,centre,real_inner_smul_right,real_inner_smul_right,ray_right,ray_right]
  apply mul_lt_mul_of_pos_left _ s.cp
  rw [sum_congr rfl (show ∀ i ∈ I, ⟪s.point I j,axis i⟫ = -s.a from
    fun i h => s.coord_hit j h),sum_const,hi.trans hj.symm,← sum_const]
  apply sum_lt_sum
  · intro i h
    by_cases h : i ∈ I
    · exact (s.coord_hit j h).ge
    exact (s.coord_out j h).le
  obtain ⟨i,h,h'⟩ := not_subset.mp (show ¬ J ⊆ I from fun ht =>
    hne (eq_of_subset_of_card_le ht (hi.trans hj.symm).le))
  exact ⟨i,h,s.coord_out j h'⟩

lemma other_cloud (hi : #I=n) (hc : Iᶜ.Nonempty) (hj : #J=n) (hne : J ≠ I) (j : Fan I) :
    dist (s.point I j) (s.centre J)^2 < s.rho := by
  rw [← s.on_cloud hi hc j,sq_dist,sq_dist,s.centre_sq hi,s.centre_sq hj]
  linarith [s.cross_inner hi hj hne j]

end Scale

end ExtremeBalls

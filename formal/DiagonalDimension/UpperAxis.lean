import DiagonalDimension.Aperture

/-! Projection price when the surviving coordinate scales are unrelated. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

omit [Fintype I] in
lemma projected_upper (μ : Law Ω) (X : Ω → I → ℤ) (S : Finset I) :
    μ.H (trim S X) ≤ ∑ i ∈ S, μ.H (fun x => X x i) := by
  induction S using Finset.induction_on with
  | empty => unfold trim; simp [H_const]
  | @insert j S hj ih =>
    rw [sum_insert hj]
    refine le_trans (μ.H_mono _ (finer (fun x => X x j) (trim S X)) ?_)
      ((H_pair_le _ _ _).trans (add_le_add_right ih _))
    intro x y e
    apply (keep_iff _).mpr
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact (Prod.mk.inj e).1
    exact (keep_iff S).mp (Prod.mk.inj e).2 i hi

lemma axis_upper (μ : Law Ω) (X : Ω → I → ℝ) (s : I → ℝ) (hs : ∀ i, s i ≠ 0)
    {R : ℝ} (hr : 0 ≤ R) {V : I → ℝ} (hv : ∀ i, 0 ≤ V i)
    (hc : ∀ i, axisV μ X i ≤ R*V i) (j : I) (S : Finset I) (hj : j ∉ S) :
    μ.H (fun x => keep S (grid s (X x))) ≤
      (∑ i, Real.log (width (V i) (s i))) - Real.log (width (V j) (s j)) +
      (Fintype.card I:ℝ) * penalty R := by
  let Y (x : Ω) := grid s (X x)
  have hS : S ⊆ univ.erase j := fun i hi =>
    mem_erase.mpr ⟨by rintro rfl; exact hj hi,mem_univ _⟩
  refine (projected_upper μ Y S).trans (le_trans
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => H_ge _ _)) ?_)
  refine (sum_le_sum fun i _ => axisCap μ X s i (hs i) hr (hv i) (hc i)).trans ?_
  rw [sum_add_distrib,sum_erase_eq_sub (mem_univ j),sum_const,nsmul_eq_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ _)) (penalty_nn hr)) _

end DiagonalDimension

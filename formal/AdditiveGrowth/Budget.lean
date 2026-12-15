import AdditiveGrowth.Rounding

/-! The resolution loss is polynomial, not exponential, in the number of summands. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

open Module

lemma budget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type*} (I : Finset ι) (A : ι → Finset E) (B U : Finset E)
      (s : ℝ), 0 < s → closeTo (B + ∑ i ∈ I, A i) U s →
      ∃ f : E → E, (∀ x, dist (f x) x ≤ s/4 ∧ dist (f x) x ≤ ε*s/16) ∧
        closeTo (B.image f + ∑ i ∈ I, (A i).image f) ↑(B + ∑ i ∈ I, A i) (ε*s/16) ∧
        #(B.image f + ∑ i ∈ I, (A i).image f) ≤ #U * (C * (#I+1)) ^ finrank ℝ E := by
  let e := (finBasis ℝ E).equivFunL
  obtain ⟨N,hN⟩ := exists_nat_gt (max ‖e.toContinuousLinearMap‖ ‖e.symm.toContinuousLinearMap‖)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  obtain ⟨H,hH⟩ := exists_nat_gt (max (4*(N:ℝ)) (16*N/ε))
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp hH
  have hp : 0 < (H:ℝ) := by linarith
  refine ⟨4*N*H+1,by omega,?_⟩
  intro ι I A B U s hs hu
  let r := s/((H:ℝ)*((#I:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have hrr : (H:ℝ)*((#I:ℝ)+1)*r = s := by unfold r; field_simp
  have hcoarse : ((#I:ℝ)+1)*((N:ℝ)*r) ≤ s/4 := by
    linarith only [hrr,mul_le_mul_of_nonneg_right h₃.le
      (show 0 ≤ ((#I:ℝ)+1)*r by positivity)]
  have hfine : ((#I:ℝ)+1)*((N:ℝ)*r) ≤ ε*s/16 := by
    linarith only [congrArg (fun x => ε*x) hrr,
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp h₄).le
        (show 0 ≤ ((#I:ℝ)+1)*r by positivity)]
  obtain ⟨hmesh,happrox⟩ := round_sum I A B hr h₂.le
  refine ⟨roundTo e r,?_,happrox.weaken hfine,?_⟩
  · intro x
    have hh : (N:ℝ)*r ≤ ((#I:ℝ)+1)*((N:ℝ)*r) := by
      rw [add_mul,one_mul]; exact le_add_of_nonneg_left (by positivity)
    have hh' := (round_dist hr h₂.le x).trans hh
    exact ⟨hh'.trans hcoarse,hh'.trans hfine⟩
  · let T := 2*H*(#I+1)
    have hT : (T:ℝ)*r = 2*s := by unfold T; push_cast; rw [← hrr]; ring
    have hh : ((#I:ℝ)+1)*((N:ℝ)*r) + s ≤ (T:ℝ)*r := by linarith
    have hpack := palette_bound hr h₁.le hmesh ((happrox.trans hu).weaken hh)
    rw [Fintype.card_fin] at hpack
    refine hpack.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    unfold T
    nlinarith

end AdditiveGrowth

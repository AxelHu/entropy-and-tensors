import SimilarityDimension.Grid

/-! Variable-diameter Euclidean lists; the metric coefficient is sharp. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω K : Type*} [Fintype Ω]

lemma near_box (x : E) {R : ℝ} (h : 0 ≤ R) :
    ∃ S : Finset (Label E), (S.card:ℝ) ≤ (2*R+3) ^ finrank ℝ E ∧
    ∀ y, ‖y-x‖ ≤ R → bucket y ∈ S := by
  let n := ⌈R⌉₊
  refine ⟨box (fun i => bucket x i - n) (fun _ => 2*n+1),?_,?_⟩
  · refine (box_card _ _).trans ?_
    rw [Finset.prod_const,card_univ,Fintype.card_fin]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    push_cast
    dsimp [n]
    linarith [Nat.ceil_lt_add_one h]
  · intro y hy
    apply box_close
    intro i
    rw [←coord_sub]
    exact (coord_bound _ _).trans (hy.trans (Nat.le_ceil _))

theorem variable_fee (μ : Law Ω) (k : Ω → K) (f : Ω → E) (M : Ω → ℝ)
    (hM : ∀ x, 0 ≤ M x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, k y = k x → ‖f y - f x‖ ≤ Real.exp (M x)*C) :
    CE μ k (fun x => bucket (f x)) ≤
    finrank ℝ E * (mean μ M + Real.log (2*C+3)) := by
  let R := fun x => Real.exp (M x)*C
  have hr x : 0 ≤ R x := mul_nonneg (Real.exp_pos _).le hC
  refine (CE_support μ _ _ (A := fun x => (2*R x+3) ^ finrank ℝ E)
    (fun x _ => pow_pos (by linarith [hr x]) _) ?_).trans ?_
  · intro x _
    obtain ⟨S,hS,hs⟩ := near_box (f x) (hr x)
    exact ⟨S,hS,fun y _ e => hs (f y) (h x y e)⟩
  · rw [←mean_const μ (Real.log _), ←mean_add, ←mean_left]
    refine mean_mono μ fun x => ?_
    rw [Real.log_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    conv_rhs => lhs; rw [←Real.log_exp (M x)]
    rw [←Real.log_mul (Real.exp_pos _).ne' (by positivity)]
    apply Real.log_le_log (by linarith [hr x])
    dsimp [R]
    linarith [Real.one_le_exp (hM x)]

end SimilarityDimension

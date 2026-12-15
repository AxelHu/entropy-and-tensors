import PlaneDiameter.Table

/-! An upper certificate bounds every finitely supported law; the lower one witnesses a single law. -/
noncomputable section
open Finset Set
namespace PlaneDiameter
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma UpperTest.bound {X : Set E} {M : ℝ} (h : UpperTest X M) : Limit X M := by
  obtain ⟨κ, hκ, z,D,y, rfl, hz,hs,he,hp⟩ := h.test
  apply limit_by_prices (total_digits hz) y
  rintro _ ⟨i,rfl⟩
  apply price_error (q:=digit z) (by norm_num [T]) he (size_digits hs) _ i
  intro j
  rw [eval_row,eval_pair]
  have h := hp j
  push_cast at h
  norm_num [error,T,Q] at h ⊢
  linarith

omit [FiniteDimensional ℝ E] [Nontrivial E] [InnerProductSpace ℝ E] in
lemma LowerTest.bound {X : Set E} {M : ℝ} (h : LowerTest X) (hX : Limit X M) :
    budget ≤ M := by
  obtain ⟨κ, hκ, z,D,y, hy, hz,hs,he,hp⟩ := h
  have hw : Law (digit z) := by
    refine ⟨fun i => div_nonneg ?_ (by norm_num [Q]),total_digits hz⟩
    exact_mod_cast hs i
  refine (test_lower (by norm_num [T]) he hw ?_).trans (hX _ hw _ hy)
  rw [eval_pair]
  apply hp.trans
  apply sub_le_sub_left
  norm_num [error,T]

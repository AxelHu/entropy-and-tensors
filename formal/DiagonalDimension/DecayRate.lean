import DiagonalDimension.Gap
import DiagonalDimension.Backward

/-! A uniform geometric contraction estimate and a common reverse bound on finite letters. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

lemma shrink_ex : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ a i, |D.r a i| ≤ r := by
  let f (p : A × I) := 1 - |D.r p.1 p.2|
  obtain ⟨δ,hδ,he⟩ := common_positive univ f
    (fun p _ => sub_pos.mpr (D.rlt p.1 p.2))
  refine ⟨1 - min δ (1/2),by linarith [min_le_right δ (1/2:ℝ)],
    sub_lt_self _ (by positivity),?_⟩
  intro a i
  have h := (min_le_left δ (1/2:ℝ)).trans (he (a,i) (mem_univ _)).le
  unfold f at h
  linarith

def shrink := D.shrink_ex.choose

lemma shrink_pos : 0 < D.shrink := D.shrink_ex.choose_spec.1

lemma shrink_lt : D.shrink < 1 := D.shrink_ex.choose_spec.2.1

lemma shrink_bound (a : A) (i : I) : |D.r a i| ≤ D.shrink := D.shrink_ex.choose_spec.2.2 a i

lemma L_decay (x : W A n) (i : I) : |D.L x i| ≤ D.shrink ^ n := by
  rw [L_prod,abs_prod]
  simpa using (prod_le_prod (s:=univ) (fun j _ => abs_nonneg (D.r (x j) i))
    fun j _ => D.shrink_bound (x j) i)

lemma L_lt (hn : 0 < n) (x : W A n) (i : I) : |D.L x i| < 1 :=
  (D.L_decay x i).trans_lt (pow_lt_one₀ D.shrink_pos.le D.shrink_lt hn.ne')

lemma regime_of_fast (hf : ∀ a i, 2*|D.r a i| ≤ 1) : ∃ M, D.Regime M := by
  let f (p : A × I) := 1/|D.r p.1 p.2|
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  obtain ⟨M,hM⟩ := exists_nat_gt C
  exact ⟨M,hf,fun a i => (div_le_iff₀ (D.rpos a i)).mp
    ((show f (a,i) ≤ C from hC (Set.mem_range_self _)).trans hM.le)⟩

end DIFS

end DiagonalDimension

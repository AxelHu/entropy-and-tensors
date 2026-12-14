import WordSpectrum.Scores
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Independent repetitions turn the next positive vector into its zero-template mask. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

def depth : ℕ → Rank
  | 0 => 0
  | d+1 => ω^(d:Rank)

lemma higher {d : ℕ} {b : Rank} (h : b < depth (d+1)) :
    ∃ n : ℕ, b ≤ depth d * n := by
  cases d with
  | zero =>
    simp only [depth,Nat.cast_zero,Ordinal.opow_zero] at h
    exact ⟨0,(Order.lt_one_iff.mp h).le.trans (by simp)⟩
  | succ d =>
    rw [depth,Nat.cast_succ,←Order.succ_eq_add_one] at h
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0_opow_succ.mp h
    exact ⟨n,hn.le⟩

variable {ι : Type} [Fintype ι] {C : Set (ι → ℝ)} {d : ℕ} {x y : ι → ℝ}

lemma amplify (hm : ∀ r ∈ C, ∀ s ∈ C, r*s ∈ C)
    (hp : ∀ r ∈ C, ∀ i, 0 < r i) (h₁ : 1 ∈ C)
    (hx : Deep C x (depth d)) (hx' : ∀ i, 0 < x i)
    (hy : ∀ i, x i = 1 ∧ y i = 1 ∨ x i < 1 ∧ y i = 0)
    (hz : ∃ i, y i = 0) : Deep C y (depth (d+1)) := by
  intro w hw
  have ht : Tendsto (fun n : ℕ => score w (x^n)) atTop (𝓝 (score w y)) := by
    apply tendsto_finset_sum
    intro i _
    simp only [Pi.pow_apply]
    apply Tendsto.const_mul
    rcases hy i with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h,h']; change Tendsto (fun n : ℕ => (1:ℝ)^n) _ _; simp only [one_pow]; exact tendsto_const_nhds
    · rw [h']; exact tendsto_pow_atTop_nhds_zero_of_lt_one (hx' i).le h
  have hs (n : ℕ) : score w y < score w (x^n) := by
    obtain ⟨j,hj⟩ := hz
    apply Finset.sum_lt_sum
    · intro i _
      rw [Pi.pow_apply]
      apply mul_le_mul_of_nonneg_left _ (hw i).le
      rcases hy i with ⟨h,h'⟩|⟨_,h'⟩
      · simp [h,h']
      · rw [h']; exact (pow_pos (hx' i) n).le
    · exact ⟨j,Finset.mem_univ _,by rw [hj,Pi.pow_apply,mul_zero]; exact mul_pos (hw j) (pow_pos (hx' j) n)⟩
  have he (n : ℕ) := deep_power hm hp h₁ hx hx' n w hw
  apply mem_stage.mpr
  refine ⟨isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n => stage_subset _ _ (he n)),?_⟩
  intro b hb
  obtain ⟨n,hn⟩ := higher hb
  apply accPt_iff_nhds.mpr
  intro V hv
  obtain ⟨m,hv',hm'⟩ := ((ht.eventually hv).and (eventually_ge_atTop n)).exists
  have hle : depth d * (n:Rank) ≤ depth d * (m:Rank) :=
    mul_le_mul_right (show (n:Rank) ≤ m by exact_mod_cast hm') _
  exact ⟨_,⟨hv',stage_anti (hn.trans hle) (he m)⟩,(hs m).ne'⟩

end WordSpectrum

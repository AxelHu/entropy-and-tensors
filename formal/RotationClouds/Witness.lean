import RotationClouds.Limit
import RotationClouds.Gap

/-! End-to-end counterexamples in Euclidean three-space. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def fixed (f : Letter → Space → Space) (K : Set Space) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ K = ⋃ i, f i '' K

theorem rotation_clouds (t : ℝ) (h : 0 < t) (h' : t ≤ 1/25) :
    (∀ i, Function.Bijective (F t i)) ∧
    (∀ i x y, dist (F t i x) (F t i y) = t * dist x y) ∧
    Function.Injective (fun w : List Letter => fun x => w.foldr (F t) x) ∧
    ∃ K : Set Space,
      (fixed (F t) K ∧ ∀ L, fixed (F t) L → L = K) ∧ 0 ∈ K ∧ north ∈ K ∧
      (∀ r : ℝ, 0 < r → 0 < externalCoveringNumber r.toNNReal K ∧
        externalCoveringNumber r.toNNReal K ≠ ⊤) ∧
      (∀ x R (r : ℝ), 0 < r → externalCoveringNumber r.toNNReal (K ∩ closedBall x R) ≠ ⊤) ∧
      Tendsto (profile K) (𝓝[>] 0) (𝓝 (upperBox K)) ∧
      Tendsto (localRate K) (𝓝[>] 0) (𝓝 (quasiAssouad K)) ∧
      upperBox K ≤ Real.log 3 / -Real.log t ∧
      Real.log 3 / -Real.log t < Real.log 2 / Real.log 5 ∧
      Real.log 2 / Real.log 5 ≤ quasiAssouad K ∧
      quasiAssouad K ≤ 3 ∧ upperBox K < quasiAssouad K := by
  have h₁ : t < 1/2 := by linarith
  have h₂ : t < 1 := by linarith
  obtain ⟨K,hf,hb,hz,hv⟩ := attractor h h₁
  have hl := box_bound h h₂ hf hb
  have hs := rate_gap h h'
  have hg := (rate_lower h h₂ hf hz hv).trans (local_le_dim K
    (div_pos log₅ (neg_pos.mpr (Real.log_neg h h₂))))
  refine ⟨sim_bijective h,sim h,word_inj h (by linarith),K,
    ⟨⟨hf.nonempty,hf.compact,hf.inv⟩,fun _ hk => sim_unique h h₁ ⟨hk.1,hk.2.1,hk.2.2⟩ hf⟩,
    hz,hv,fun r hr => ⟨externalCoveringNumber_pos_iff.mpr hf.nonempty,
      finite_cover h h₂ hf hb hr⟩,?_,box_limit h h₂ hf hb,tendsto_local K,
    hl,hs,hg,dim_le_three K,lt_of_le_of_lt hl (hs.trans_le hg)⟩
  exact fun x R r hr => ne_top_of_le_ne_top (ENat.coe_ne_top _) (grid x K hr)

theorem arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < (1/(25:ℝ)^m) ∧ 1/(25:ℝ)^m ≤ 1/25 ∧
      Real.log 3 / -Real.log (1/(25:ℝ)^m) < ε := by
  have hl : 0 < Real.log 25 := Real.log_pos (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.log 3 / (ε * Real.log 25))
  refine ⟨k+1,by positivity,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num)
      (Nat.succ_ne_zero k))
  · rw [one_div,Real.log_inv,neg_neg,Real.log_pow]
    push_cast
    rw [div_lt_iff₀ (mul_pos (by positivity) hl)]
    linarith [(div_lt_iff₀ (mul_pos hε hl)).mp hk,mul_pos hε hl]

end RotationClouds

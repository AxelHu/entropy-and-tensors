import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-! Dyadic scales used both for the maps and for covering numbers. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def s (n : ℕ) : ℝ := (1/2:ℝ)^n

@[simp] lemma s_zero : s 0 = 1 := by simp [s]
@[simp] lemma s_one : s 1 = 1/2 := by simp [s]
lemma s_pos (n : ℕ) : 0 < s n := by unfold s; positivity
lemma s_nonneg (n : ℕ) : 0 ≤ s n := (s_pos _).le
lemma s_add (n m : ℕ) : s (n+m) = s n * s m := pow_add _ _ _
lemma s_mul (n : ℕ) : s n * 2^n = 1 := by
  rw [s, ← mul_pow]; norm_num
lemma mul_s (n : ℕ) : 2^n * s n = 1 := by rw [mul_comm, s_mul]
lemma s_anti {a b : ℕ} (h : a ≤ b) : s b ≤ s a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma s_le_one (n : ℕ) : s n ≤ 1 := (s_anti (Nat.zero_le n)).trans_eq s_zero
lemma s_tendsto : Tendsto s atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def radius (n : ℕ) : ℝ≥0 := ⟨s n, s_nonneg n⟩

@[simp] lemma coe_radius (n : ℕ) : (radius n : ℝ) = s n := rfl

lemma nat_mul_s (n : ℕ) : ((2^n:ℕ):ℝ) * s n = 1 := by
  push_cast; exact mul_s n

end OscillatingBox

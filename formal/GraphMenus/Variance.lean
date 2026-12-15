import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A weighted variance estimate directly from the CAT(0) inequality.
Only an infimum is needed: no assumption about compactness, geodesic
completeness, or the dimension of the ambient space enters. -/
open Finset
noncomputable section
namespace GraphMenus
variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

def CN (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∀ t : ℝ, 0 < t → t < 1 → ∃ z : X, ∀ u : X,
    dist z u ^ 2 ≤ (1-t)*dist x u ^ 2 + t*dist y u ^ 2 - t*(1-t)*dist x y ^ 2

def moment (w : ι → ℝ) (x : ι → X) (z : X) := ∑ i, w i * dist z (x i) ^ 2

theorem moment_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → X) (z : X) :
    0 ≤ moment w x z := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem cn_step (hX : CN X) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : ι → X) (z : X) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    (∑ i, w i) * (⨅ y, moment w x y) ≤
      (1-t)^2*(∑ i, w i)*moment w x z + t * ∑ i, w i * moment w x (x i) := by
  set S := ∑ i, w i
  have hs : ∀ i, (⨅ y, moment w x y) ≤
      (1-t)*moment w x z + t*moment w x (x i) - t*(1-t)*dist z (x i)^2*S := by
    intro i
    obtain ⟨p,hp⟩ := hX z (x i) t ht hu
    refine le_trans (ciInf_le ⟨0, Set.forall_mem_range.mpr (moment_nonneg hw x)⟩ p) ?_
    unfold moment S
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    nlinarith only [mul_le_mul_of_nonneg_left (hp (x j)) (hw j)]
  have hn := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hs i) (hw i))
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at hn
  have hf : ∑ i, w i * (t*(1-t)*dist z (x i)^2*S) = t*(1-t)*S*moment w x z := by
    unfold moment
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hg : ∑ i, w i * (t*moment w x (x i)) = t * ∑ i, w i * moment w x (x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [← mul_sub, hf,hg,← sum_mul,← sum_mul] at hn
  change S * _ ≤ S * _ + _ - _ at hn
  linarith

theorem variance [Nonempty X] (hX : CN X) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < ∑ i, w i) (x : ι → X) :
    2 * (∑ i, w i) * (⨅ y, moment w x y) ≤ ∑ i, w i * moment w x (x i) := by
  set S := ∑ i, w i
  set V := ⨅ y, moment w x y
  set Q := ∑ i, w i * moment w x (x i)
  have hq : 0 ≤ Q := sum_nonneg fun i _ => mul_nonneg (hw i) (moment_nonneg hw x _)
  by_contra! h
  have hp : 0 < S*V := by linarith
  obtain ⟨t, ht, ht'⟩ := exists_between
    (lt_min (by norm_num : (0:ℝ)<1)
      (show 0 < (2*S*V-Q)/(S*V) from div_pos (by linarith) hp))
  obtain ⟨hu,hv⟩ := lt_min_iff.mp ht'
  have hl : 0 < (1-t)^2*S := mul_pos (sq_pos_of_pos (by linarith)) hS
  have hd : (S*V-t*Q)/((1-t)^2*S) ≤ V := by
    apply le_ciInf
    intro z
    rw [div_le_iff₀ hl, mul_comm (moment _ _ _)]
    exact sub_le_iff_le_add.mpr (cn_step hX hw x z ht hu)
  have hz := (div_le_iff₀ hl).mp hd
  have hk := (lt_div_iff₀ hp).mp hv
  nlinarith only [hz, mul_lt_mul_of_pos_left hk ht]
end GraphMenus

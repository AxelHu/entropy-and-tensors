import CommutingGraph.Heisenberg
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! One eighth is approached by path probabilities but is never attained. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open Filter Topology

lemma Rows.flat [Fintype H] (R : Rows H) (h : ∀ x, R.rank x ≤ 2) :
    8*R.walk = (Fintype.card H:ℤ)^4 + budget (Fintype.card H) := by
  have he : R.high = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun x hx => (h x).not_gt (R.mem_high.mp hx))
  have hb := R.bill_sum
  have hg := R.gap_identity
  rw [he,Finset.sum_empty] at hb
  rw [R.gap_zero (by simp [he])] at hg
  rw [R.walk_split,Rows.budget]
  linarith only [hb,hg]

lemma path_exact (k : ℕ) :
    path (Heis 2 k) = (1+5*((4:ℝ)^k)⁻¹+2*(((4:ℝ)^k)⁻¹)^2)/8 := by
  let R := (Heis.cover 2 k).rows
  have hn : (Fintype.card (Plane 2 k):ℝ) = 4^k := by
    rw [Heis.order]
    push_cast
    rw [←mul_pow];norm_num
  have he : 8*(R.walk:ℝ) = (Fintype.card (Plane 2 k):ℝ)^4 +
      (Fintype.card (Plane 2 k):ℝ)^2*(5*Fintype.card (Plane 2 k)+2) := by
    have h := R.flat Heis.rank_le
    unfold Rows.budget at h
    exact_mod_cast h
  rw [hn] at he
  rw [(Heis.cover 2 k).compute,hn]
  change (R.walk:ℝ) / _ = _
  have hne : (4:ℝ)^k ≠ 0 := by positivity
  field_simp
  linarith only [he]

theorem path_limit : Tendsto (fun k => path (Heis 2 k)) atTop (𝓝 (1/8)) := by
  have h : Tendsto (fun k : ℕ => ((4:ℝ)^k)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).inv_tendsto_atTop
  have he := ((tendsto_const_nhds (x:=(1:ℝ))).add (h.const_mul 5) |>.add
    ((h.pow 2).const_mul 2)).div_const 8
  simpa only [path_exact,mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using he

def pathValues : Set ℝ :=
  {a | ∃ (G : Type) (_ : Group G) (_ : Fintype G), path G = a}

theorem positive_gap : (1/8:ℝ) ∈ closure pathValues \ pathValues := by
  refine ⟨mem_closure_of_tendsto path_limit (Eventually.of_forall
    (fun k => ⟨Heis 2 k,inferInstance,inferInstance,rfl⟩)),?_⟩
  rintro ⟨G,hg,hf,h⟩
  exact path_ne_eighth G h

#print axioms positive_gap

end CommutingGraph

import DiagonalDimension.GroupRate
import DiagonalDimension.StrictAdvance
import DiagonalDimension.NoDrift

/-! The saturation alternative for arbitrary finite signed diagonal ratios. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I)

open Filter Topology

lemma quick (sep : D.Separate) (hs : D.Strict S) (h : 0 < D.surplus S)
    (hf : ∀ a i, 2*|D.r a i| ≤ 1) : False := by
  obtain ⟨M,hm⟩ := D.regime_of_fast hf
  obtain ⟨k,β,hβ,ha⟩ := D.possible_advance S hm sep hs h
  exact D.no_drift S k β D.toll hβ ha

theorem strict_exact (sep : D.Separate) (hs : D.Strict S) : D.s S = D.R S := by
  refine (D.s_exact S).antisymm ?_
  by_contra! hl
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one D.shrink_pos.le D.shrink_lt).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (he.and (log_small (Fintype.card A) (sub_pos.mpr hl)))
  let m := 2*N+1
  have hm : Odd m := ⟨N,rfl⟩
  obtain ⟨h₁,h₂⟩ := hN m (by unfold m;omega)
  refine (D.group hm.pos).quick S (D.group_separate sep hm) (D.group_strict S hs hm.pos) ?_ ?_
  · have hc : (D.group hm.pos).colorCost ≤
        (Fintype.card A:ℝ) * Real.log (m+1) := D.type_cost m (D.law m)
    rw [surplus,group_s,group_R]
    linarith
  · intro x i
    change 2 * |D.L x i| ≤ 1
    linarith [D.L_decay x i]

end DIFS

end DiagonalDimension

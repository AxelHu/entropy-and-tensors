import Anticipation.SetRate

/-! The lower and upper Assouad dimensions of the support. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

noncomputable def lower (F : Set ℝ) : ℝ := sSup {s : ℝ | Low F s}
noncomputable def upper (F : Set ℝ) : ℝ := sInf {s : ℝ | High F s}

theorem low_at_most {s : ℝ} (h : Low K s) : s ≤ 1/4 := by
  by_contra! ha
  obtain ⟨t,l,r⟩ := exists_between ha
  exact r.not_ge (compatible inhabited_K h (all_above l))

theorem high_at_least {s : ℝ} (h : High K s) : 1/4 ≤ s := by
  by_contra! ha
  obtain ⟨t,l,r⟩ := exists_between ha
  exact l.not_ge (compatible inhabited_K (all_below (h.1.trans l.le) r) h)

theorem lower_K : lower K = 1/4 := by
  have h : (0:ℝ) ∈ {s : ℝ | Low K s} := all_below le_rfl (by norm_num)
  have b : (1/4:ℝ) ∈ upperBounds {s : ℝ | Low K s} := fun _ g => low_at_most g
  refine le_antisymm (csSup_le ⟨_,h⟩ b) ?_
  have p : 0 ≤ lower K := le_csSup ⟨_,b⟩ h
  by_contra! g
  obtain ⟨t,l,r⟩ := exists_between g
  exact l.not_ge (le_csSup ⟨_,b⟩ (all_below (p.trans l.le) r))

theorem upper_K : upper K = 1/4 := by
  have h : (1:ℝ) ∈ {s : ℝ | High K s} := all_above (by norm_num)
  have b : (1/4:ℝ) ∈ lowerBounds {s : ℝ | High K s} := fun _ g => high_at_least g
  refine le_antisymm ?_ (le_csInf ⟨_,h⟩ b)
  by_contra! g
  obtain ⟨t,l,r⟩ := exists_between g
  exact r.not_ge (csInf_le ⟨_,b⟩ (all_above l))

end Anticipation

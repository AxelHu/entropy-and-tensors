import SpectralResidue.Ray

/-! The quantitative reduction lemma. A direct sum followed by a fold
gives the hypothesis on the exponential prices. -/
namespace SpectralResidue.Ray
open Filter Topology Real

lemma fold_estimate {w x y b : ℝ} (hw : 0 < w) (hy : 0 ≤ y)
    (h : exp (x/w) ≤ exp (y/w) + exp (b/w)) :
    x ≤ y + w * exp (b/w) := by
  have he : 1 ≤ exp (y/w) := Real.one_le_exp_iff.mpr <| by positivity
  have hd := (div_le_div_of_nonneg_right h (exp_pos (y/w)).le)
  rw [← exp_sub, add_div, div_self (exp_pos _).ne'] at hd
  have hi := div_le_self (exp_pos (b/w)).le he
  have hu := Real.add_one_le_exp (x/w - y/w)
  have hh : (x-y)/w ≤ exp (b/w) := by rw [sub_div]; linarith
  have hl := (div_le_iff₀' hw).mp hh
  linarith

variable (R S : Ray)

theorem lift_le {w b c : ℝ} (hw : 0 < w) (hc : 0 < c)
    (h : ∀ s : ℝ, 0 < s → exp (R.price s / w) ≤
      exp (S.price s / w) + exp ((b - s*c) / w)) :
    R.residue ≤ S.residue := by
  have hb : Tendsto (fun s ↦ (b-s*c)/w) atTop atBot := by
    refine tendsto_atBot.2 fun r ↦ ?_
    filter_upwards [eventually_ge_atTop ((b-r*w)/c)] with s hs
    rw [div_le_iff₀ hc] at hs
    rw [div_le_iff₀ hw]
    linarith
  have hu := S.tendsto_residue.add ((Real.tendsto_exp_atBot.comp hb).const_mul w)
  rw [mul_zero, add_zero] at hu
  refine le_of_tendsto_of_tendsto R.tendsto_residue hu ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact fold_estimate hw (S.price_nonneg _ hs) (h s hs)

theorem lift_invariant {w b c : ℝ} (hw : 0 < w) (hc : 0 < c)
    (h : ∀ s : ℝ, 0 < s →
      |exp (R.price s / w) - exp (S.price s / w)| ≤ exp ((b - s*c) / w)) :
    R.residue = S.residue := by
  apply le_antisymm
  · refine R.lift_le S (b := b) hw hc fun s hs ↦ ?_
    linarith [(abs_le.mp (h s hs)).2]
  · refine S.lift_le R (b := b) hw hc fun s hs ↦ ?_
    linarith [(abs_le.mp (h s hs)).1]

end SpectralResidue.Ray

import ExactTuza.Charge
import ExactTuza.Loss

/-! The short-side union of any long system is bounded by its weighted mean block size plus a multiple of Bollobás slack. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def slackCost (b L : ℕ) := totalCost b L*lossFactor b L + L

theorem short_union (hb : 2 ≤ b) (hm : b ≤ m) (hl : s.Long m) (hh : a+b ≤ L*m) :
    (#s.Y:ℝ) ≤ s.area + (slackCost b L:ℝ)*m^b*(1-s.W) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hw := sub_nonneg.mpr s.W_le
  have hp : (m:ℝ)^2 ≤ (m:ℝ)^(b+1) :=
    by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < m) (by omega : 2 ≤ b+1)
  have hd := s.defects (by omega) hh
  apply le_of_mul_le_mul_right _ hm'
  refine (area_bound hb hm hl hh).trans ?_
  have hi := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (totalCost b L))
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (Nat.cast_nonneg L)) hw
  refine (add_le_add (add_le_add le_rfl hi) hu).trans_eq ?_
  unfold slackCost
  push_cast
  rw [pow_succ]
  ring

#print axioms short_union

end Sys

end ExactTuza

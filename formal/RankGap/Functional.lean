import RankGap.Comparison
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.DeriveFintype

/-! # A field-independent linear rank inequality on eight variables -/
namespace RankGap
noncomputable section

inductive Point where
  | A | B | C | D | E | F | G | H
  deriving DecidableEq, Fintype, Repr

open Point
abbrev Profile := Finset Point → ℝ

/-- The linear inequality in expanded form. It uses only sums, not
intersections or auxiliary variables. Its nonnegative side contains
the rank cone of subspaces over every field. -/
def gap (h : Profile) : ℝ :=
  3 * h {A} + 2 * h {B} + h {C} + h {F} + 2 * h {G} +
  2 * h {A, C} + h {B, C} + h {C, H} + 2 * h {D, E} + h {G, H} +
  3 * h {A, B, D} + h {A, B, H} + h {A, C, E} + 2 * h {A, F, G} +
  h {B, C, F} + h {B, E, G} + 2 * h {C, D, G} + h {A, B, C, G} +
  h {A, B, C, H} + 2 * h {D, E, F, H} -
  h {D} - h {H} - h {A, B} - 2 * h {A, F} - h {A, G} - h {B, E} -
  h {C, D} - h {C, G} - h {D, H} - 5 * h {A, B, C} -
  h {A, C, G} - h {A, C, H} - h {A, D, E} - h {B, C, G} -
  h {D, E, F} - h {D, E, G} - h {A, B, D, E} - h {A, B, C, D, G}

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
local notation "S" => Submodule K V

def profile (X : Point → S) : Profile := fun U => r (U.sup X)

private lemma inf_r (U W : S) : r (U ⊓ W) = r U + r W - r (U ⊔ W) := by
  linarith only [modlaw U W]

set_option maxHeartbeats 2000000 in
/-- The bound holds over arbitrary division rings, with unrestricted
finite dimensions. -/
theorem field_nonneg (X : Point → S) : 0 ≤ gap (profile X) := by
  have h := estimate_probe (X A) (X B) (X C) (X D) (X E) (X F) (X G) (X H)
  unfold probe penalty evenTax oddTax at h
  simp only [charge_eq, loss_sup, inf_r, sup_comm, sup_left_comm] at h
  simp only [gap,profile,Finset.sup_insert,Finset.sup_singleton]
  linarith only [h]

end
end RankGap

import RotationClouds.Maps

/-! Either first rotation can be read off the primitive denominator modulo five. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

abbrev Triple (k : Type) := k × k × k

def spin {k : Type} [Ring k] : Bool → Triple k → Triple k
  | false, (x,y,z) => (3*x - 4*y, 4*x + 3*y, 5*z)
  | true, (x,y,z) => (5*x,3*y - 4*z,4*y + 3*z)

def lift (u : Triple ℤ) : Space := !₂[(u.1:ℝ),(u.2.1:ℝ),(u.2.2:ℝ)]
def seed : Triple ℤ := (0,1,0)
def numerator (w : List Bool) : Triple ℤ := w.foldr spin seed

def good (u : Triple (ZMod 5)) : Prop :=
  u = (0,1,0) ∨
  (u.2.1 ≠ 0 ∧ ((u.2.2 = 0 ∧ u.1 = 2*u.2.1) ∨ (u.1 = 0 ∧ u.2.2 = 3*u.2.1)))

instance (u : Triple (ZMod 5)) : Decidable (good u) := by unfold good; infer_instance

set_option maxHeartbeats 1500000 in
lemma mod_check : ∀ (u : Triple (ZMod 5)), good u →
    good (spin false u) ∧ good (spin true u) ∧
    (spin false u).2.2 = 0 ∧ (spin true u).2.2 ≠ 0 := by
  decide +kernel

def residue (u : Triple ℤ) : Triple (ZMod 5) := (u.1,u.2.1,u.2.2)

lemma residue_spin (i : Bool) (x : Triple ℤ) :
    residue (spin i x) = spin i (residue x) := by
  cases i <;> simp [residue,spin]

lemma primitive (w : List Bool) : good (residue (numerator w)) := by
  induction w with
  | nil => exact Or.inl (by simp [residue,numerator,seed])
  | cons i w ih =>
    change good (residue (spin i (numerator w)))
    rw [residue_spin]
    cases i
    · exact (mod_check _ ih).1
    · exact (mod_check _ ih).2.1

lemma recover {i j : Bool} {u v : List Bool}
    (h : numerator (i::u) = numerator (j::v)) : i = j := by
  have he := congrArg residue h
  change residue (spin i (numerator u)) = residue (spin j (numerator v)) at he
  rw [residue_spin,residue_spin] at he
  have hu := mod_check _ (primitive u)
  have hv := mod_check _ (primitive v)
  cases i <;> cases j
  · rfl
  · exact (hv.2.2.2 (he ▸ hu.2.2.1)).elim
  · exact (hu.2.2.2 (he.symm ▸ hv.2.2.1)).elim
  · rfl

end RotationClouds

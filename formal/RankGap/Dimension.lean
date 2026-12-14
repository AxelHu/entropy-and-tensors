import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Elementary dimension estimates used for the eight-observation gap -/
namespace RankGap
noncomputable section
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
local notation "S" => Submodule K V

/-- Dimension, viewed in the real numbers so that subtraction is exact. -/
def r (A : S) : ℝ := Module.finrank K A

/-- The dimension of the image of A modulo B. -/
def loss (A B : S) : ℝ := r A - r (A ⊓ B)

lemma modlaw (A B : S) : r (A ⊔ B) + r (A ⊓ B) = r A + r B := by
  unfold r
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

lemma mono {A B : S} (h : A ≤ B) : r A ≤ r B := by
  unfold r
  exact_mod_cast Submodule.finrank_mono h

omit [FiniteDimensional K V] in
lemma nonneg (A : S) : 0 ≤ r A := Nat.cast_nonneg _

lemma loss_sup (A B : S) : loss A B = r (A ⊔ B) - r B := by
  unfold loss; linarith only [modlaw A B]

lemma loss_nn (A B : S) : 0 ≤ loss A B := sub_nonneg.mpr (mono inf_le_left)

lemma left {A B : S} (h : A ≤ B) (C : S) : loss A C ≤ loss B C := by
  rw [loss_sup,loss_sup]
  exact sub_le_sub_right (mono (sup_le_sup h le_rfl)) (r C)

lemma right {A B : S} (h : A ≤ B) (C : S) : loss C B ≤ loss C A :=
  sub_le_sub_left (mono (inf_le_inf le_rfl h)) (r C)

lemma split (A B C : S) : loss A C ≤ loss A B + loss B C := by
  unfold loss
  have h := modlaw (A ⊓ B) (B ⊓ C)
  have h₁ := mono (show A ⊓ B ⊔ B ⊓ C ≤ B from sup_le inf_le_right inf_le_left)
  have h₂ := mono (show (A ⊓ B) ⊓ (B ⊓ C) ≤ A ⊓ C from
    inf_le_inf inf_le_left inf_le_right)
  linarith only [h, h₁, h₂]

lemma subadd (A B : S) : r (A ⊔ B) ≤ r A + r B := by
  linarith only [modlaw A B,nonneg (A ⊓ B)]

lemma restrict_r (Z A B : S) : r (Z ⊓ A) ≤ r (Z ⊓ B) + loss A B := by
  have h := left (inf_le_right : Z ⊓ A ≤ A) B
  unfold loss at h ⊢
  have h' := mono (show Z ⊓ A ⊓ B ≤ Z ⊓ B from inf_le_inf inf_le_left le_rfl)
  linarith only [h,h']

lemma add_r (Z A B : S) :
    r (Z ⊓ A) + r (Z ⊓ B) ≤ r Z + r (Z ⊓ (A ⊓ B)) := by
  have h := modlaw (Z ⊓ A) (Z ⊓ B)
  have h' := mono (show Z ⊓ A ⊔ Z ⊓ B ≤ Z from sup_le inf_le_left inf_le_left)
  have h'' := mono (show Z ⊓ A ⊓ (Z ⊓ B) ≤ Z ⊓ (A ⊓ B) from
    le_inf (inf_le_left.trans inf_le_left) (inf_le_inf inf_le_right inf_le_right))
  linarith only [h,h',h'']

lemma inf_add (Z A B : S) :
    r (Z ⊓ A) + r (Z ⊓ B) ≤ r (Z ⊓ (A ⊔ B)) + r (A ⊓ B) := by
  have h := modlaw (Z ⊓ A) (Z ⊓ B)
  have h' := mono (show Z ⊓ A ⊔ Z ⊓ B ≤ Z ⊓ (A ⊔ B) from
    sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right))
  have h'' := mono (show Z ⊓ A ⊓ (Z ⊓ B) ≤ A ⊓ B from inf_le_inf inf_le_right inf_le_right)
  linarith only [h,h',h'']

end
end RankGap

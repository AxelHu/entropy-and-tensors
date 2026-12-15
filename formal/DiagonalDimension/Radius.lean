import DiagonalDimension.System

/-! One common invariant rectangle, including all finite stopping points. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

lemma radius_ex : ∃ R : ℕ, 1 ≤ R ∧ ∀ a i, |D.b a i| ≤ (R:ℝ) * (1 - |D.r a i|) := by
  let f (p : A × I) := |D.b p.1 p.2| / (1 - |D.r p.1 p.2|)
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  obtain ⟨R,hR⟩ := exists_nat_gt C
  refine ⟨R+1,by omega,fun a i => ?_⟩
  rw [←div_le_iff₀ (sub_pos.mpr (D.rlt a i))]
  refine (show f (a,i) ≤ C from hC (Set.mem_range_self _)).trans ?_
  push_cast
  linarith

def radius := D.radius_ex.choose

lemma radius_pos : 1 ≤ D.radius := D.radius_ex.choose_spec.1

lemma bcap (a : A) (i : I) : |D.b a i| ≤ (D.radius:ℝ) * (1 - |D.r a i|) :=
  D.radius_ex.choose_spec.2 a i

lemma translation_cap (x : List A) (i : I) :
    |D.trn x i| ≤ (D.radius:ℝ) * (1 - |D.rat x i|) := by
  induction x with
  | nil => simp [trn,rat]
  | cons a x ih =>
    simp only [trn,rat,Pi.add_apply,Pi.mul_apply,abs_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [D.bcap a i,mul_le_mul_of_nonneg_left ih (abs_nonneg (D.r a i))]

lemma Bcap (x : W A n) (i : I) : |D.B x i| ≤ (D.radius:ℝ) := by
  refine (D.translation_cap _ i).trans ?_
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (abs_nonneg _))

end DIFS

end DiagonalDimension

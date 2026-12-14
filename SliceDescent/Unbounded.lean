import SliceDescent.Rational
import SliceDescent.RadicalCover
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A single base field and a single algebraic extension, with
unbounded ratio even for a single trilinear form at a time. -/
namespace SliceDescent
open Finset
noncomputable section

def exampleTensor (m : ℕ) : (Fin 3 → Finset (Fin (3*m))) → Ground := cube param

abbrev Closure := AlgebraicClosure Ground

theorem exponential (m : ℕ) :
    sr Ground (form (exampleTensor m)) = 8^m ∧
    sr Closure (extend Closure (exampleTensor m)) * 4^m ≤ 3*27^m := by
  letI : CharP Ground 2 := charP_of_injective_algebraMap
    (IsFractionRing.injective Poly Ground) 2
  have ex (i : Fin (3*m)) : ∃ z : Closure, algebraMap Ground Closure (param i) = z^2 := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap Ground Closure (param i)) (by decide : 0 < 2)
    exact ⟨z,hz.symm⟩
  choose s hs using ex
  constructor
  · rw [exampleTensor,cube_full hs (roots_free hs),Fintype.card_fin,pow_mul]
    rfl
  · apply (Nat.mul_le_mul_right _ (cube_drop hs)).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 3 (few_low m)

theorem unbounded (R : ℕ) :
    ∃ m, R * sr Closure (extend Closure (exampleTensor m)) <
      sr Ground (form (exampleTensor m)) := by
  obtain ⟨m,hm⟩ := growth R
  obtain ⟨h,e⟩ := exponential m
  refine ⟨m,?_⟩
  rw [h]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (4:ℕ)^m by positivity)
  rw [mul_assoc,← mul_pow]
  apply (Nat.mul_le_mul_left R e).trans_lt
  rw [← mul_assoc,mul_comm R 3]
  exact hm

end
end SliceDescent

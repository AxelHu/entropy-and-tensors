import ReplicaBounds.Bundle
import Mathlib.Tactic.Linarith

/-!
Both deterministic balancing steps: round one residue to one of
two lifts, and bisect a weighted collection of nonzero differences.
-/

namespace ReplicaBounds
open Finset
variable {J : Type*} [Fintype J]

def energy (x : J → ℤ) := ∑ j, (x j)^2

theorem round_step (x v : J → ℤ) (a B : ℤ) (ha : 0 ≤ a) (hb : a < B) :
    ∃ l : ℤ, (l = a ∨ l = a-B) ∧
       4 * energy (fun j => x j + l * v j) ≤ 4 * energy x + B^2 * energy v := by
  let E (l : ℤ) := 4 * energy (fun j => x j + l * v j)
  let C := 4 * energy x + B^2 * energy v
  have id : (B-a) * E a + a * E (a-B) =
      B*C - B*(B-2*a)^2*energy v := by
    unfold E C energy
    simp_rw [mul_sum,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hB : 0 < B := by omega
  have pos : 0 ≤ B*(B-2*a)^2*energy v :=
    mul_nonneg (mul_nonneg hB.le (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
  by_cases e : E a ≤ C
  · exact ⟨a, Or.inl rfl,e⟩
  · refine ⟨a-B, Or.inr rfl,?_⟩
    change E (a-B) ≤ C
    by_contra! r
    have p := mul_lt_mul_of_pos_left (lt_of_not_ge e) (sub_pos.mpr hb)
    have q := mul_le_mul_of_nonneg_left r.le ha
    linarith

theorem bisect {X : Type*} [AddCommGroup X] [Fintype X]
    (f : J → X →+ Bit) (c : J → ℤ) (nz : ∀ j, f j ≠ 0) :
    ∃ x, 2 * (∑ j, if f j x = 0 then c j else 0) ≤ ∑ j, c j := by
  have avg : ∑ x, (∑ j, c j * Walsh.sign (f j x)) = 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum,fun j => Walsh.vanishes _ (nz j),mul_zero]; simp
  by_contra! h
  have p : 0 < ∑ x, (∑ j, c j * Walsh.sign (f j x)) := by
    apply sum_pos (fun x _ => ?_) univ_nonempty
    have e (j : J) : c j * Walsh.sign (f j x) =
        2 * (if f j x = 0 then c j else 0) - c j := by
      by_cases h' : f j x = 0 <;> simp [Walsh.sign,Walsh.u,h']; ring
    simp_rw [e,sum_sub_distrib,← mul_sum]
    exact sub_pos.mpr (h x)
  exact (ne_of_gt p) avg

end ReplicaBounds

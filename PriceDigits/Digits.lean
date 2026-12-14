import PriceDigits.Exchange
import Mathlib.Algebra.BigOperators.Fin

/-! A downward-closed set of base-p slots represents an initial interval. -/
noncomputable section
namespace PriceDigits
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def budget (p : ℕ) (s : Fin n → Prop) :=
  ∑ i, if s i then (p-1)*p^i.val else 0

theorem repr (s : Fin n → Prop) (init : ∀ i j, i ≤ j → s j → s i) (a : ℕ)
    (ha : a ≤ budget p s) :
    ∃ d : Fin n → ℕ, (∀ i, d i < p) ∧ (∀ i, d i ≠ 0 → s i) ∧
      ∑ i, d i * p^i.val = a := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  induction n generalizing a with
  | zero =>
    refine ⟨fun _ => 0,fun _ => pos,by simp,?_⟩
    simpa [budget,eq_comm] using ha
  | succ n ih =>
    by_cases h : s 0
    · have e : budget p s = p-1 + p * budget p (fun i : Fin n => s i.succ) := by
        unfold budget
        rw [Fin.sum_univ_succ,Finset.mul_sum]
        simp [h,pow_succ,mul_ite,mul_comm,mul_assoc]
      rw [e] at ha
      have hl : a / p ≤ budget p (fun i : Fin n => s i.succ) := by
        rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,mul_comm _ p]
        omega
      obtain ⟨d,hp,hs,eq⟩ := ih (fun i : Fin n => s i.succ)
        (fun i j le => init _ _ (Fin.succ_le_succ_iff.mpr le)) (a / p) hl
      refine ⟨Fin.cons (a % p) d,?_,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact Nat.mod_lt a pos
        | succ i => simpa using hp i
      · intro i
        cases i using Fin.cases with
        | zero => exact fun _ => h
        | succ i => simpa using hs i
      · rw [Fin.sum_univ_succ]
        convert Nat.mod_add_div a p using 1
        rw [← eq, Finset.mul_sum]
        simp [pow_succ,mul_comm,mul_left_comm]
    · have nn : ∀ i, ¬ s i := fun i hi => h (init _ _ (Fin.zero_le i) hi)
      refine ⟨fun _ => 0,fun _ => pos,by simp,?_⟩
      simpa [budget,nn,eq_comm] using ha

end PriceDigits

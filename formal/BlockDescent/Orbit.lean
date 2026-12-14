import BlockDescent.Operator
import Mathlib.Data.Nat.Factorial.Basic

/-! A sufficiently long finite trajectory of a partial function is periodic in its tail. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {A : Type*} [Finite A] {B L D : ℕ}

lemma repeats (x : ℕ → A) (large : Nat.card A ≤ B) :
    ∃ i j : ℕ, i < j ∧ j ≤ B ∧ x i = x j := by
  have hn : ¬Injective (fun t : Fin (B+1) => x t.val) := by
    intro hi
    have q := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_fin] at q
    omega
  obtain ⟨i,j,e,ne⟩ := not_injective_iff.mp hn
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨i,j,h,Nat.le_of_lt_succ j.isLt,e⟩
  · exact ⟨j,i,h,Nat.le_of_lt_succ i.isLt,e.symm⟩

lemma tail (x : ℕ → A) (large : Nat.card A ≤ B)
    (step : ∀ i j, i < L → j < L → x i = x j → x (i+1) = x (j+1))
    {n : ℕ} (start : B ≤ n) (stop : n + B.factorial ≤ L) :
    x (n+B.factorial) = x n := by
  obtain ⟨i,j,hij,hj,e⟩ := repeats x large
  have eq (k : ℕ) (hk : j+k ≤ L) : x (i+k) = x (j+k) := by
    induction k with
    | zero => exact e
    | succ k ih => exact step (i+k) (j+k) (by omega) (by omega) (ih (by omega))
  have times (t : ℕ) (ht : n+(j-i)*t ≤ L) : x (n+(j-i)*t) = x n := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ] at ht ⊢
      refine Eq.trans ?_ (ih (by omega))
      have z := (eq (n+(j-i)*t-i) (by omega)).symm
      rw [show j+(n+(j-i)*t-i) = n+((j-i)*t+(j-i)) by omega,
        show i+(n+(j-i)*t-i) = n+(j-i)*t by omega] at z
      exact z
  obtain ⟨t,ht⟩ := Nat.dvd_factorial (by omega : 0 < j-i) (show j-i ≤ B by omega)
  rw [ht] at stop ⊢
  exact times t stop

lemma fact_size [Nonempty A] (large : Nat.card A ≤ B) : B ≤ B.factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (Nat.card_pos.trans_le large) le_rfl)

end
end BlockDescent

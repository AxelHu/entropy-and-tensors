import BlockDescent.Reach

/-! An exponential saving for every strictly expanding subgroup. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {p q n k : ℕ} {F : Probe H A C} {S T : Submodule ℤ A}

lemma beats {a b r m : ℕ} (a0 : 0 < a) (h : a < b) (hr : m*a ≤ r) :
    m*a^r ≤ b^r := by
  have f (n : ℕ) : (a+n)*a^n ≤ a*b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,←mul_assoc a]
      refine le_trans ?_ (Nat.mul_le_mul_right b ih)
      rw [←mul_assoc, mul_right_comm, mul_right_comm (a+n)]
      apply Nat.mul_le_mul_right
      nlinarith [Nat.mul_le_mul_left (a+n) h]
  apply Nat.le_of_mul_le_mul_left _ a0
  rw [←mul_assoc,mul_comm a m]
  exact le_trans (Nat.mul_le_mul_right _ (by omega : m*a ≤ a+r)) (f r)

variable [Finite A] [Finite C]

lemma discount (F : Probe H A C) (p : ℕ) (hq : 0 < q) (M : ℕ) :
    ∃ b : ℕ, ∀ r ≥ b, 0 < r ∧ ∀ S : Submodule ℤ A,
      Nat.card S ^ p < Nat.card (reach F S)^q →
      M * Nat.card S ^ (p*r) ≤ Nat.card (reach F S) ^ (q*r - 1) := by
  obtain ⟨a,ha⟩ := Finite.exists_le fun S : Submodule ℤ A =>
    M * Nat.card (reach F S) * Nat.card S^p
  refine ⟨a+1,fun r hr => ⟨by omega,fun S h => ?_⟩⟩
  have w := beats (pow_pos (Nat.card_pos (α:=S)) p) h
    (le_trans (ha S) (by omega : a ≤ r))
  rw [←pow_mul,←pow_mul] at w
  have pos : 0 < q*r := Nat.mul_pos hq (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=reach F S))
  rw [←pow_succ,Nat.sub_add_cancel pos,mul_right_comm]
  exact w

def Miss (F : Probe H A C) (S : Submodule ℤ A) (x : Fin n → S)
    (w : Fin k → Fin n → H) :=
  S ≠ ⊥ ∧ span ℤ (Set.range (fun i => (x i).val)) = S ∧
    ∀ j, readRow F (fun i => (x i).val) (w j) = 0

omit [Finite A] [Finite C] in
lemma scarce [Finite H] {M : ℕ} (x : Fin n → S) (good : S ≠ ⊥ →
    M * Nat.card S ^ n ≤ Nat.card (reach F S) ^ k) :
    Nat.card {w : Fin k → Fin n → H // Miss F S x w} * M * Nat.card (Fin n → S) ≤
      Nat.card (Fin k → Fin n → H) := by
  by_cases hv : S ≠ ⊥ ∧ span ℤ (Set.range (fun u => (x u).val)) = S
  · have eq : Miss F S x = (fun w : Fin k → Fin n → H =>
        ∀ j, readRow F (fun i => (x i).val) (w j) = 0) := by
      funext w
      exact propext ⟨fun h => h.2.2,fun h => ⟨hv.1,hv.2,h⟩⟩
    rw [eq,Nat.card_fun,Nat.card_fin]
    apply count_kernel
    rw [read_range,hv.2]
    exact good hv.1
  · haveI : IsEmpty {w : Fin k → Fin n → H // Miss F S x w} :=
      ⟨fun w => hv ⟨w.property.1,w.property.2.1⟩⟩
    simp

end
end BlockDescent

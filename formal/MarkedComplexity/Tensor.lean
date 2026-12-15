import MarkedComplexity.Defect
import Mathlib.Tactic.Ring

namespace MarkedComplexity
open Finset

/-- The coordinate form of membership in the span of the t-th tensor powers. -/
def Dep (t : ℕ) : Prop :=
  ∃ c : J → F, ∀ i : Fin t → Fin 6,
  ∏ h, mark (i h) = ∑ j, c j * (∏ h, row j (i h))

theorem dep_one : Dep 1 := by
  refine ⟨fun j ↦ if j.val < 6 then 1 else 0, fun i ↦ ?_⟩
  simp only [Fin.prod_univ_one]
  suffices ∀ a, mark a = ∑ j : J, (if j.val < 6 then 1 else 0) * row j a from this _
  decide +kernel

def contract (M : Fin 6 → Fin 6 → F) : F :=
  M 0 1 + M 0 2 + M 0 3 + M 0 4 + M 0 5 +
  M 1 2 + M 1 3 + M 1 4 + M 1 5 +
  M 2 3 + M 2 4 + M 2 5 + M 3 4 + M 3 5 + M 4 5

lemma square_contract (v : V) (c : F) :
    contract (fun x y ↦ c * (v x * v y)) = c * test v := by
  unfold contract test
  ring

theorem square_free (c : J → F) :
    ¬∀ a b, mark a * mark b = ∑ j, c j * (row j a * row j b) := by
  intro h
  have he : test mark = ∑ j, c j * test (row j) := by
    rw [← one_mul (test mark), ← square_contract]
    simp_rw [← square_contract]
    unfold contract
    simp only [one_mul, h, sum_add_distrib]
  simp [mark_test, rows_test] at he

theorem dep_high (t : ℕ) : ¬Dep (t+2) := by
  rintro ⟨c,h⟩
  refine square_free (fun j ↦ c j * ((row j 0) ^ t)) ?_
  intro a b
  have e := h (Fin.cons a (Fin.cons b (fun _ : Fin t ↦ (0 : Fin 6))))
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, prod_const,
    card_univ, Fintype.card_fin] at e
  rw [show mark 0 = 1 by rfl, one_pow, mul_one] at e
  rw [e]
  exact sum_congr rfl fun j _ ↦ by ring

theorem threshold : Dep 1 ∧ ∀ t > 1, ¬Dep t := by
  refine ⟨dep_one, fun t ht ↦ ?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
  rw [Nat.add_comm]
  exact dep_high r

end MarkedComplexity

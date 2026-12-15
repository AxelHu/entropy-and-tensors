import ExactTuza.System

/-! Incidence accounting independent of the set-pair inequalities. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

variable {α β : Type} [DecidableEq β] {I : Finset α} {Y : Finset β}
  {A : α → Finset β} {u b : ℕ}

lemma degrees (I : Finset α) (Y : Finset β) (A : α → Finset β)
    (ha : ∀ i ∈ I, #(A i) ≤ b) :
    ∑ y ∈ Y, #(I.filter (fun i => y ∈ A i)) ≤ #I*b := by
  have e (y : β) : #(I.filter (fun i => y ∈ A i)) = ∑ i ∈ I, if y ∈ A i then 1 else 0 := by
    simp [sum_boole]
  simp_rw [e]
  rw [sum_comm]
  simp_rw [sum_boole,Nat.cast_id]
  exact le_trans (sum_le_sum fun i hi =>
    (card_le_card (show Y.filter (· ∈ A i) ⊆ A i from fun _ he =>
      (mem_filter.mp he).2)).trans (ha i hi)) (by simp [mul_comm])

lemma incidence (hd : ∀ y ∈ Y, u ≤ #(I.filter (fun i => y ∈ A i)))
    (ha : ∀ i ∈ I, #(A i) ≤ b) : #Y*u ≤ #I*b := by
  have h := (sum_le_sum hd).trans (degrees _ _ _ ha)
  simpa using h

lemma incidence_mul (v : ℕ) (hd : ∀ y ∈ Y, u ≤ v* #(I.filter (fun i => y ∈ A i)))
    (ha : ∀ i ∈ I, #(A i) ≤ b) : #Y*u ≤ v*(#I*b) := by
  have h := sum_le_sum hd
  rw [sum_const,smul_eq_mul,← mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left _ (degrees _ _ _ ha))

lemma marked_count (I : Finset α) (g : α → ℕ) (u : ℕ) :
    #(I.filter fun i => u ≤ g i)*u ≤ ∑ i ∈ I, g i := by
  have h := sum_le_sum (s:=I.filter fun i => u ≤ g i)
    (f:=fun _ => u) (g:=g) fun i hi => (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul] at h
  exact h.trans (sum_le_sum_of_subset (filter_subset _ _))

end ExactTuza

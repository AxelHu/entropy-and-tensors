import ValuedHulls.Slots
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An exchange into each active colour gives disjoint sets of next moves.
Count completions with a partially pinned block, keeping a lower bound at full size. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E C : Type*} [Fintype E] {A : Finset C} {F : Finset (E → C)}
  {s : Finset E} {m u : ℕ} {c : C}

lemma count_moves (hf : ∀ σ ∈ F, Balanced m σ) (ha : Switches A F)
    (hc : c ∈ A) (hs : (pin F c s).Nonempty) :
    #A * (m - #s) ≤ #(moves F c s) := by
  obtain ⟨σ,h⟩ := hs
  obtain ⟨hσ,hsub⟩ := mem_pin.mp h
  have hx (d) (hd : d ∈ A) :
      ∃ τ ∈ pin F c s, slots τ c \ s ⊆ slots σ d := by
    by_cases e : c = d
    · subst d
      exact ⟨σ,h,sdiff_subset⟩
    obtain ⟨τ,hτ,ht,he,_⟩ := ha σ hσ c hc d hd e s hsub
    exact ⟨τ,mem_pin.mpr ⟨hτ,ht⟩,he⟩
  letI : Nonempty C := ⟨c⟩
  choose! f h₁ h₂ using hx
  let M (d) := slots (f d) c \ s
  have dis : (A : Set C).PairwiseDisjoint M := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro x hxi hxj
    exact hij ((mem_slots.mp (h₂ i hi hxi)).symm.trans (mem_slots.mp (h₂ j hj hxj)))
  have cnt (i) (hi : i ∈ A) : #(M i) = m - #s := by
    obtain ⟨hh,he⟩ := mem_pin.mp (h₁ i hi)
    unfold M
    rw [card_sdiff_of_subset he,hf _ hh c]
  have bound : A.biUnion M ⊆ moves F c s := by
    intro x h'
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h'
    exact mem_biUnion.mpr ⟨_,h₁ i hi,hx⟩
  have H := card_le_card bound
  rw [card_biUnion dis, sum_congr rfl cnt,sum_const,nsmul_eq_mul,Nat.cast_id] at H
  exact H

lemma pin_bound (hf : ∀ σ ∈ F, Balanced m σ) (ha : Switches A F) (hc : c ∈ A)
    (hu : ∀ t, #t = m → (pin F c t).Nonempty → u ≤ #(pin F c t))
    (hs : (pin F c s).Nonempty) :
    #A ^ (m - #s) * u ≤ #(pin F c s) := by
  generalize he : m - #s = n
  induction n generalizing s with
  | zero =>
    obtain ⟨σ,hσ⟩ := hs
    obtain ⟨hh,he'⟩ := mem_pin.mp hσ
    have ht := (card_le_card he').trans_eq (hf _ hh c)
    rw [pow_zero,one_mul]
    exact hu s (by omega) ⟨_,hσ⟩
  | succ n ih =>
    have hN := count_moves hf ha hc hs
    rw [he] at hN
    let N := moves F c s
    have aux (x) (hx : x ∈ N) : #A ^ n * u ≤ #(pin F c (insert x s)) := by
      obtain ⟨σ,hσ,hx'⟩ := mem_biUnion.mp hx
      have hx₀ := (mem_sdiff.mp hx').2
      exact ih ⟨σ,(next_iff hx₀).mpr ⟨hσ,hx'⟩⟩ (by rw [card_insert_of_notMem hx₀]; omega)
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    calc
      _ = #A * (n+1) * (#A ^ n * u) := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ #N * (#A ^ n * u) := Nat.mul_le_mul_right _ hN
      _ = ∑ _x ∈ N, #A ^ n * u := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ x ∈ N, #(pin F c (insert x s)) := sum_le_sum aux
      _ = _ := (count_next hf c s).trans (by rw [he])

end ValuedHulls

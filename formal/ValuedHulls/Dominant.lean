import ValuedHulls.Initial
import ValuedHulls.Cycle

/-! A single dominant determinant term on a principal block.
The columns in the complement are supported on the diagonal. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {B K Γ : Type*} [Fintype B] [DecidableEq B] [Field K]
  [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}

lemma dominant (A : Matrix B B K) (S : Finset B) (π : Equiv.Perm B)
    (hπ : ∀ j ∉ S, π j = j)
    (hg : ∀ j, 0 < ν (A (π j) j))
    (hc : ∀ j ∉ S, ∀ i ≠ j, A i j = 0)
    (hd : ∀ j ∈ S, ∀ i ∈ S, i ≠ π j → ν (A i j) < ν (A (π j) j)) :
    ν A.det = ∏ j, ν (A (π j) j) := by
  let val (τ : Equiv.Perm B) := ∏ i, ν (A (τ i) i)
  have pos : 0 < val π := Finset.prod_pos (fun i _ => hg i)
  have term (τ : Equiv.Perm B) :
      ν ((↑(↑τ.sign : ℤ) : K) * ∏ i, A (τ i) i) = val τ := by
    rcases Int.units_eq_one_or τ.sign with h | h <;> simp [h,val,map_prod]
  rw [Matrix.det_apply',ν.map_sum_eq_of_lt (mem_univ π)]
  · exact term π
  intro τ hτ
  rw [term,term]
  by_cases z : ∃ i, ν (A (τ i) i) = 0
  · obtain ⟨i,hi⟩ := z
    have e : val τ = 0 := prod_eq_zero (mem_univ i) hi
    exact e.symm ▸ pos
  have h₀ (i) : 0 < ν (A (τ i) i) := ν.pos_iff.mpr (fun e => z ⟨i,by simp [e]⟩)
  have hef (i) (hi : i ∉ S) : τ i = i := by
    by_contra hn
    exact (ν.pos_iff.mp (h₀ i)) (hc i hi _ hn)
  have hst (i) (he : τ i ≠ π i) : ν (A (τ i) i) < ν (A (π i) i) := by
    have hi : i ∈ S := by
      by_contra hh
      exact he ((hef i hh).trans (hπ i hh).symm)
    have hj : τ i ∈ S := by
      by_contra hn
      exact hn ((τ.injective (hef _ hn)).symm ▸ hi)
    exact hd _ hi _ hj he
  refine Finset.prod_lt_prod (fun i _ => h₀ i) ?_ ?_
  · intro i _
    by_cases e : τ i = π i
    · exact le_of_eq (by rw [e])
    exact (hst _ e).le
  by_contra! hn
  have ht : τ = π := by
    ext i
    exact by_contra fun e => (hst i e).not_ge (hn _ (mem_univ _))
  exact (mem_sdiff.mp hτ).2 (mem_singleton.mpr ht)

end ValuedHulls

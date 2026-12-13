import SecretForcing.Telescope
import SecretForcing.Tower
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sets

/-!
# Polymatroid duality, access equations and minors

The linear functional used below is balanced. After dualizing and
contracting some auxiliaries, all dependence on the original singleton
prices is therefore invisible to the test.
-/
namespace GuardedDuality
open SecretForcing
open scoped Classical
noncomputable section

namespace Dual
variable {α : Type*} [Fintype α] (r : Rank α)

def price (S : Set α) : ℝ := ∑ i ∈ S.toFinset, r.h {i}

lemma modular (A B : Set α) :
    price r (A ∪ B) + price r (A ∩ B) = price r A + price r B := by
  unfold price
  rw [Set.toFinset_union,Set.toFinset_inter]
  exact Finset.sum_union_inter

@[simp] lemma single (a : α) : price r {a} = r.h {a} := by simp [price]
@[simp] lemma empty : price r ∅ = 0 := by simp [price]

lemma cap (S : Set α) : r.h S ≤ price r S := by
  have total (T : Finset α) : r.h (↑T : Set α) ≤ ∑ i ∈ T, r.h {i} := by
    induction T using Finset.induction_on with
    | empty => simp [r.empty]
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi,Finset.coe_insert,
        show insert i (T : Set α) = ({i} : Set α) ∪ (T : Set α) by ext; simp]
      exact (r.subadd _ _).trans (add_le_add le_rfl ih)
  simpa [price] using total S.toFinset

lemma join {A B : Set α} (hd : Disjoint A B) :
    price r (A ∪ B) = price r A + price r B := by
  simpa [Set.disjoint_iff_inter_eq_empty.mp hd] using modular r A B

def rank : Rank α where
  h S := r.h Sᶜ + price r S - r.h Set.univ
  empty := by simp
  mono := by
    intro A B h
    have g := join r (A := B \ A) (B := A) (Set.disjoint_sdiff_left)
    rw [show B \ A ∪ A = B by tauto_set] at g
    have j := r.subadd Bᶜ (B \ A)
    rw [show Bᶜ ∪ B \ A = Aᶜ by tauto_set] at j
    linarith only [g,j,cap r (B \ A)]
  submod A B := by
    rw [Set.compl_union,Set.compl_inter]
    linarith only [r.submod Aᶜ Bᶜ,modular r A B]

lemma single_le (a : α) : (rank r).h {a} ≤ r.h {a} := by
  simp only [rank,single]
  linarith only [r.mono (Set.subset_univ ({a} : Set α)ᶜ)]

lemma access (d : α) (S : Set α) (hd : d ∉ S) :
    (rank r).c {d} S = r.h {d} - r.c {d} ({d} ∪ S)ᶜ := by
  have j : {d} ∪ ({d} ∪ S)ᶜ = Sᶜ := by ext x; simp; grind
  have g : Disjoint ({d} : Set α) S := by simp [hd]
  simp only [Rank.c,rank,j,join r g,single]
  linarith

/-- First dualize, then contract E and restrict to M. Taking complements
inside M now amounts to contracting the *other* auxiliaries F. -/
lemma minor {E M S : Set α} (hd : Disjoint M E) (hs : S ⊆ M) :
    r.c S (E ∪ M)ᶜ =
      (rank r).c (M \ S) E - (rank r).c M E + price r S := by
  have g := join r (A := M \ S) (B := S) Set.disjoint_sdiff_left
  rw [show M \ S ∪ S = M by tauto_set] at g
  have c : (M \ S ∪ E)ᶜ = S ∪ (E ∪ M)ᶜ := by
    rw [Set.disjoint_iff_inter_eq_empty] at hd
    tauto_set
  have b : (M ∪ E)ᶜ = (E ∪ M)ᶜ := by rw [Set.union_comm]
  simp only [Rank.c,rank,c,b,join r hd,join r (hd.mono_left Set.diff_subset)]
  linarith

end Dual
end
end GuardedDuality

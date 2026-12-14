import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pair the stubs of a loopless multigraph. Its prescribed degrees will
be the highest weights in a product of two-by-two determinants. -/
namespace CyclicCovers
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Vec (I : Type*) := I → ℤ

def dir (i : I) : Vec I := Pi.single i 1

omit [Fintype I] in
@[simp] lemma dir_eq (i : I) : dir i i = 1 := Pi.single_eq_same ..
omit [Fintype I] in
lemma dir_ne {i j : I} (h : i ≠ j) : dir i j = 0 := Pi.single_eq_of_ne h.symm _

@[simp] lemma dir_sum (i : I) : ∑ j, dir i j = 1 := by
  simp only [dir,Pi.single_apply,sum_ite_eq',mem_univ,ite_true]

def box (l : Vec I) := Fintype.piFinset (fun i => Icc 0 (l i))

lemma box_iff {l a : Vec I} : a ∈ box l ↔ ∀ i, 0 ≤ a i ∧ a i ≤ l i := by
  simp only [box,Fintype.mem_piFinset,mem_Icc]

lemma dir_mem {l : Vec I} (h : ∀ i, 0 ≤ l i) (i : I) (hi : 1 ≤ l i) :
    dir i ∈ box l := by
  apply box_iff.mpr
  intro j
  by_cases he : i = j
  · subst j; rw [dir_eq]; exact ⟨by decide,hi⟩
  rw [dir_ne he]; exact ⟨le_rfl,h _⟩

def Admissible (l : Vec I) (m : ℕ) : Prop :=
  (∀ i, 0 ≤ l i ∧ l i ≤ m) ∧ ∑ i, l i = 2*m

lemma peel {l : Vec I} {m : ℕ} (h : Admissible l (m+1)) :
    ∃ i j : I, i ≠ j ∧ Admissible (l - dir i - dir j) m := by
  obtain ⟨hb,hs⟩ := h
  push_cast at hb hs
  have hn : Nonempty I := by
    by_contra! he
    simp at hs
    omega
  obtain ⟨i,_,hi⟩ := exists_max_image univ l univ_nonempty
  have hp : ∃ j ∈ univ.erase i, 0 < l j := by
    by_contra! he
    have hp' : ∑ j ∈ univ.erase i, l j ≤ 0 := sum_nonpos he
    rw [← add_sum_erase _ _ (mem_univ i)] at hs
    have := (hb i).2
    omega
  obtain ⟨k,hk,hk'⟩ := hp
  obtain ⟨j,hj,hj'⟩ := exists_max_image _ l ⟨k,hk⟩
  have e := (mem_erase.mp hj).1
  refine ⟨i,j,e.symm,?_,?_⟩
  · intro r
    have ht := hj' k hk
    have hu := hi j (mem_univ _)
    have hd := hb r
    simp only [Pi.sub_apply]
    by_cases ei : i = r
    · subst r
      rw [dir_eq,dir_ne e]
      omega
    rw [dir_ne ei]
    by_cases ej : j = r
    · subst r; rw [dir_eq]; omega
    rw [dir_ne ej]
    have hv := hj' r (mem_erase.mpr ⟨Ne.symm ei,mem_univ r⟩)
    have ha : l i + l j + l r ≤ ∑ t, l t := by
      have e₀ : ∑ t ∈ ({i,j,r} : Finset I), l t = l i + (l j + l r) := by
        rw [sum_insert (by simp [e.symm,ei]),sum_insert (by simp [ej]),sum_singleton]
      rw [add_assoc,← e₀]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => (hb x).1)
    omega
  · simp only [Pi.sub_apply,sum_sub_distrib,dir_sum]
    omega

omit [DecidableEq I] in
lemma admissible_zero {l : Vec I} (h : Admissible l 0) : l = 0 := by
  funext i
  have := h.1 i
  simp only [Pi.zero_apply]
  omega

end CyclicCovers

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Conditional counts for labelled blocks.  A switch moves all unpinned
positions of one block into any other block, leaving the pinned positions in place. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E C : Type*} [Fintype E]

def slots (σ : E → C) (c : C) := univ.filter fun x => σ x = c

@[simp] lemma mem_slots {σ : E → C} {c : C} {x : E} :
    x ∈ slots σ c ↔ σ x = c := by simp [slots]

def Balanced (m : ℕ) (σ : E → C) := ∀ c, #(slots σ c) = m

def Switches (A : Finset C) (F : Finset (E → C)) :=
  ∀ σ ∈ F, ∀ c ∈ A, ∀ d ∈ A, c ≠ d → ∀ s ⊆ slots σ c,
    ∃ τ ∈ F, s ⊆ slots τ c ∧ slots τ c \ s ⊆ slots σ d ∧
      ∀ e, e ≠ c → e ≠ d → slots τ e = slots σ e

def pin (F : Finset (E → C)) (c : C) (s : Finset E) :=
  F.filter fun σ => s ⊆ slots σ c

@[simp] lemma mem_pin {F : Finset (E → C)} {c : C} {s : Finset E} {σ : E → C} :
    σ ∈ pin F c s ↔ σ ∈ F ∧ s ⊆ slots σ c := by simp [pin]

def moves (F : Finset (E → C)) (c : C) (s : Finset E) :=
  (pin F c s).biUnion fun σ => slots σ c \ s

variable {F : Finset (E → C)} {c : C} {s : Finset E} {m : ℕ}

lemma next_iff {x : E} {σ : E → C} (hx : x ∉ s) :
    σ ∈ pin F c (insert x s) ↔ σ ∈ pin F c s ∧ x ∈ slots σ c \ s := by
  simp only [mem_pin,insert_subset_iff,mem_sdiff,hx]
  tauto

lemma count_next (hf : ∀ σ ∈ F, Balanced m σ) (c : C) (s : Finset E) :
    ∑ x ∈ moves F c s, #(pin F c (insert x s)) = (m - #s) * #(pin F c s) := by
  let U := pin F c s
  let N := moves F c s
  have hn (x : E) (hx : x ∈ N) : x ∉ s := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp h).2
  have ha (x : E) (hx : x ∈ N) :
      pin F c (insert x s) = U.filter fun σ => x ∈ slots σ c \ s := by
    ext σ
    rw [mem_filter]
    exact next_iff (hn x hx)
  have hb (σ) (hσ : σ ∈ U) : N.filter (· ∈ slots σ c \ s) = slots σ c \ s := by
    ext x
    exact mem_filter.trans ⟨And.right, fun hx => ⟨mem_biUnion.mpr ⟨_,hσ,hx⟩,hx⟩⟩
  calc
    _ = ∑ x ∈ N, ∑ σ ∈ U, if x ∈ slots σ c \ s then 1 else 0 := by
      exact sum_congr rfl (fun x h => by rw [ha x h,card_filter])
    _ = ∑ _σ ∈ U, (m - #s) := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro σ hσ
      obtain ⟨h,h'⟩ := mem_pin.mp hσ
      rw [← card_filter,hb σ hσ,card_sdiff_of_subset h',hf σ h c]
    _ = _ := by rw [sum_const, nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

end ValuedHulls

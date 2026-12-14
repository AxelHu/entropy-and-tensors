import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TautoSet

/-!
# A rank calculus for schemes with one normalized secret

The arguments apply to any polymatroid respecting the authorized and
unauthorized sets. We do not assume that the alternative scheme is linear.
-/

namespace SecretForcing

structure Rank (α : Type*) where
  h : Set α → ℝ
  empty : h ∅ = 0
  mono : Monotone h
  submod : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B

namespace Rank
variable {α : Type*} (r : Rank α) {A B C D : Set α}

noncomputable def c (A B : Set α) := r.h (A ∪ B) - r.h B

@[simp] lemma zero (A : Set α) : r.c A ∅ = r.h A := by
  simp [c,r.empty]
@[simp] lemma no_data (A : Set α) : r.c ∅ A = 0 := by
  simp [c]

lemma nn (A B : Set α) : 0 ≤ r.c A B :=
  sub_nonneg.mpr (r.mono Set.subset_union_right)

lemma left (h : A ⊆ B) (C : Set α) : r.c A C ≤ r.c B C :=
  sub_le_sub (r.mono (Set.union_subset_union h (Set.Subset.refl C))) le_rfl

lemma anti (A : Set α) (h : B ⊆ C) : r.c A C ≤ r.c A B := by
  have u := r.submod (A ∪ B) C
  rw [show (A ∪ B) ∪ C = A ∪ C by tauto_set] at u
  have v := r.mono (show B ⊆ (A ∪ B) ∩ C by tauto_set)
  unfold c
  linarith

lemma bound (A B : Set α) : r.c A B ≤ r.h A := by
  simpa using r.anti A (Set.empty_subset B)

lemma chain (A B C : Set α) :
    r.c (A ∪ B) C = r.c A C + r.c B (A ∪ C) := by
  unfold c
  rw [show (A ∪ B) ∪ C = B ∪ (A ∪ C) by tauto_set]
  linarith

lemma swap (A B C : Set α) :
    r.c A C + r.c B (A ∪ C) = r.c B C + r.c A (B ∪ C) := by
  rw [← r.chain, ← r.chain, Set.union_comm A B]

lemma add_cost (A B C : Set α) : r.c B C ≤ r.c A C + r.c B (A ∪ C) := by
  rw [r.swap]
  exact le_add_of_nonneg_right (r.nn _ _)

lemma triangle (A B C : Set α) : r.c B C ≤ r.c A C + r.c B A :=
  (r.add_cost A B C).trans (add_le_add le_rfl (r.anti B Set.subset_union_left))

lemma recover (A : Set α) (h : B ⊆ C) (ha : r.c A B = 0) : r.c A C = 0 :=
  le_antisymm ((r.anti A h).trans ha.le) (r.nn _ _)

lemma unit (ha : r.c D B = 1) (hb : r.c D (A ∪ B) = 0) :
    1 ≤ r.c A B := by
  linarith only [ha,hb,r.swap A D B,r.nn A (D ∪ B)]

/-- Changing the conditioning set by a fixed group of players preserves
the polymatroid axioms. -/
noncomputable def contract (A : Set α) : Rank α where
  h B := r.c B A
  empty := r.no_data _
  mono := fun _ _ h => r.left h _
  submod B C := by
    have u := r.submod (B ∪ A) (C ∪ A)
    rw [show B ∪ A ∪ (C ∪ A) = B ∪ C ∪ A by tauto_set,
        show (B ∪ A) ∩ (C ∪ A) = B ∩ C ∪ A by tauto_set] at u
    unfold c
    linarith

lemma contract_c (A B C : Set α) : (r.contract A).c B C = r.c B (C ∪ A) := by
  simp only [contract,c,Set.union_assoc]
  linarith

end Rank
end SecretForcing

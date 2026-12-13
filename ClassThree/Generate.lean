import ClassThree.Score

/-! # Generation by the active intersections of an offender -/
namespace ClassThree
open Subgroup
variable {G : Type*} [Group G] [Finite G] {A B C D : Subgroup G}

structure Tight (A B C D : Subgroup G) : Prop where
  bad : 0 < score A B C D
  small : ∀ M : Subgroup G, 0 < score (A ⊓ M) (B ⊓ M) (C ⊓ M) (D ⊓ M) → M = ⊤

namespace Tight

omit [Finite G] in
lemma left (h : Tight A B C D) : Tight B A C D :=
  ⟨by rw [swap₁]; exact h.bad, fun M p => h.small M (by rwa [swap₁] at p)⟩

omit [Finite G] in
lemma right (h : Tight A B C D) : Tight A B D C :=
  ⟨by rw [swap₂]; exact h.bad, fun M p => h.small M (by rwa [swap₂] at p)⟩

theorem triangle (h : Tight A B C D) (M : Subgroup G)
    (e : A ⊓ B ≤ M) (f : A ⊓ C ≤ M) (g : B ⊓ C ≤ M) : M = ⊤ := by
  have hm (X Y : Subgroup G) : (X ⊓ M) ⊓ (Y ⊓ M) = (X ⊓ Y) ⊓ M := by
    rw [inf_inf_inf_comm,inf_idem]
  have d := h.bad
  apply h.small
  unfold score at *
  simp only [hm]
  rw [inf_eq_left.mpr e,inf_eq_left.mpr f,inf_eq_left.mpr g]
  linarith only [d, loss M (show A ⊓ D ≤ A from inf_le_left),
    loss M (show B ⊓ D ≤ B from inf_le_left),
    wt_le (show C ⊓ D ⊓ M ≤ C ⊓ D from inf_le_left),
    wt_le (show A ⊓ B ⊓ C ⊓ M ≤ A ⊓ B ⊓ C from inf_le_left),
    wt_le (show A ⊓ B ⊓ D ⊓ M ≤ A ⊓ B ⊓ D from inf_le_left)]

theorem fork (h : Tight A B C D) (M : Subgroup G)
    (e : A ⊓ C ≤ M) (f : A ⊓ D ≤ M) (g : B ⊓ D ≤ M) : M = ⊤ := by
  have hm (X Y : Subgroup G) : (X ⊓ M) ⊓ (Y ⊓ M) = (X ⊓ Y) ⊓ M := by
    rw [inf_inf_inf_comm,inf_idem]
  have d := h.bad
  apply h.small
  unfold score at *
  simp only [hm]
  rw [inf_eq_left.mpr e,inf_eq_left.mpr f,inf_eq_left.mpr g]
  linarith only [d, loss M (show A ⊓ B ≤ A from inf_le_left),
    loss M (show B ⊓ C ≤ B from inf_le_left),
    wt_le (show C ⊓ D ⊓ M ≤ C ⊓ D from inf_le_left),
    wt_le (show A ⊓ B ⊓ C ⊓ M ≤ A ⊓ B ⊓ C from inf_le_left),
    wt_le (show A ⊓ B ⊓ D ⊓ M ≤ A ⊓ B ⊓ D from inf_le_left)]

theorem axes (h : Tight A B C D) : (A ⊓ B) ⊔ (A ⊓ C) ⊔ (B ⊓ C) = ⊤ :=
  h.triangle _ (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left) le_sup_right

theorem abc (h : Tight A B C D) : (A ⊓ B) ⊔ C = ⊤ :=
  h.triangle _ le_sup_left (inf_le_right.trans le_sup_right) (inf_le_right.trans le_sup_right)

theorem acb (h : Tight A B C D) : (A ⊓ C) ⊔ B = ⊤ :=
  h.triangle _ (inf_le_right.trans le_sup_right) le_sup_left (inf_le_left.trans le_sup_right)

theorem acd (h : Tight A B C D) : (A ⊓ C) ⊔ D = ⊤ :=
  h.fork _ le_sup_left (inf_le_right.trans le_sup_right) (inf_le_right.trans le_sup_right)

theorem ab (h : Tight A B C D) : A ⊔ B = ⊤ :=
  top_unique (h.acb ▸ sup_le_sup_right inf_le_left _)

theorem ac (h : Tight A B C D) : A ⊔ C = ⊤ :=
  top_unique (h.abc ▸ sup_le_sup_right inf_le_left _)

theorem cd (h : Tight A B C D) : C ⊔ D = ⊤ :=
  top_unique (h.acd ▸ sup_le_sup_right inf_le_right _)

end Tight
end ClassThree

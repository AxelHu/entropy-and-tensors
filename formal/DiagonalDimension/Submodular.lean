import DiagonalDimension.RateLimit

/-! The exact projection entropies form a submodular function of coordinates. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable (S T : Finset I)

lemma label_iff (x y : W A n) : D.label S x = D.label S y ↔
    D.L x = D.L y ∧ ∀ j ∈ S, D.B x j = D.B y j := by
  simp only [label,Prod.mk.injEq,X,keep_iff]

lemma label_subset (h : S ⊆ T) (x y : W A n) (h' : D.label T x = D.label T y) :
    D.label S x = D.label S y := by
  rw [label_iff] at h' ⊢
  exact ⟨h'.1,fun i hi => h'.2 i (h hi)⟩

lemma label_union (x y : W A n) :
    D.label (S ∪ T) x = D.label (S ∪ T) y ↔
      finer (D.label S) (D.label T) x = finer (D.label S) (D.label T) y := by
  rw [D.label_iff (S∪T) x y]
  simp only [finer,Prod.mk.injEq,D.label_iff]
  simp only [mem_union]
  grind

lemma E_submodular (n : ℕ) :
    D.E (S ∪ T) n + D.E (S ∩ T) n ≤ D.E S n + D.E T n := by
  have h : (D.law n).H (finer (D.label (S ∩ T)) (D.label T)) = D.E T n := by
    apply Law.H_congr
    intro x y
    simp only [finer,Prod.mk.injEq]
    exact and_iff_right_of_imp (D.label_subset _ _ inter_subset_right x y)
  have he := CE_coarse (D.law n) (D.label S) (D.label (S ∩ T)) (D.label T)
    (D.label_subset _ _ inter_subset_left)
  rw [CE,CE,h,←(D.law n).H_congr (D.label_union S T)] at he
  unfold E at *
  linarith

lemma R_submodular : D.R (S ∪ T) + D.R (S ∩ T) ≤ D.R S + D.R T := by
  refine le_of_tendsto_of_tendsto' ((D.E_limit _).add (D.E_limit _))
    ((D.E_limit _).add (D.E_limit _)) fun n => ?_
  simpa only [add_div] using div_le_div_of_nonneg_right (D.E_submodular S T n)
    (Nat.cast_nonneg (α:=ℝ) n)

end DIFS

end DiagonalDimension

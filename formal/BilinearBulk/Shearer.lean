import BilinearBulk.Opposite

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable (A : Submodule K (Bi K V))
variable [FiniteDimensional K V]
variable (ha : ∀ B ∈ A, ZeroDiag B) (W : Finset V)
    (hs : Submodule.span K (W : Set V) = ⊤)
include ha hs in
theorem ladder (S : Finset V) (hS : S ⊆ W) :
    finrank K A + finrank K (silenced A (W \ S)) ≤
      finrank K (silenced A S) + finrank K (silenced A W) +
      ∑ x ∈ S, finrank K (A.map (BilinearExplosion.test x)) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : silenced A ∅ = A := by ext; simp [silenced]
    have h : W \ (∅ : Finset V) = W := by ext; simp
    rw [h,e,sum_empty,add_zero]
  | @insert x S hx ih =>
    let T := W \ insert x S
    have hw := insert_subset_iff.mp hS
    have eq : insert x (S ∪ T) = W := by
      ext y
      simp only [mem_insert,mem_union,mem_sdiff,T]
      have b := @hw.2 y
      by_cases h : y = x
      · subst y;simp [hw.1]
      tauto
    have ec : insert x T = W \ S := by
      ext y
      simp only [mem_insert,mem_sdiff,T]
      by_cases h : y = x
      · subst y;simp [hw.1,hx]
      tauto
    have a := both_steps A ha S T x (by rw [eq]; exact hs)
    rw [ec] at a
    rw [sum_insert hx]
    have u := ih hw.2
    change _ + finrank K (silenced A T) ≤ _
    omega

include ha hs in
theorem shearer :
    2*finrank K A ≤ ∑ x ∈ W, finrank K (A.map (BilinearExplosion.test x)) := by
  have h := ladder A ha W hs W (Finset.Subset.refl W)
  have e : silenced A ∅ = A := by ext; simp [silenced]
  have w : silenced A W = ⊥ := by
    apply eq_bot_iff.mpr
    intro B hB
    have k : (⊤ : Submodule K V) ≤ LinearMap.ker B := by
      rw [← hs]
      exact Submodule.span_le.mpr (fun _ hx => silenced_zero A hB hx)
    change B = 0
    apply LinearMap.ext
    intro x
    exact k (show x ∈ (⊤ : Submodule K V) from trivial)
  have hx : W \ W = (∅ : Finset V) := by ext; simp
  rw [hx,e,w,finrank_bot] at h
  omega


end BilinearBulk
end

import DiagonalDimension.PairCondition

/-! Finite observation families with fixed-type representative labels. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω) (k : Ω → K) (f : Ω → X) (g : Ω → Y)

lemma CE_match (h : ∀ x y, 0 < μ.p x → 0 < μ.p y → (k x = k y ↔ f x = f y)) :
    CE μ k g = CE μ f g := by
  rw [CE,CE,H_equiv μ h]
  exact congrArg (· - μ.H f) (H_equiv μ fun x y hx hy => by
    simp only [finer,Prod.mk.injEq,h x y hx hy])

lemma CE_swap : CE μ (finer k f) g = CE μ (finer f k) g :=
  CE_match _ _ _ _ fun _ _ _ _ => by simp [finer,and_comm]

variable {J : Type*}

def observe (S : Finset J) (F : Ω → J → X) (x : Ω) (j : J) : Option X :=
  if j ∈ S then some (F x j) else none

lemma CE_family_aux (S : Finset J) (F : Ω → J → X) :
    CE μ k (observe S F) ≤ ∑ i ∈ S, CE μ k (fun x => F x i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,CE_zero μ k _ (by intro x y _;funext j;simp [observe])]
  | @insert i S hi ih =>
    rw [sum_insert hi]
    refine le_trans (CE_mono μ k _ (finer (fun x => F x i) (observe S F)) ?_)
      ((CE_pair_le _ _ _ _).trans (add_le_add_right ih _))
    intro x y _ h
    funext j
    by_cases he : j = i
    · subst j
      simp [observe,(Prod.mk.inj h).1]
    · simpa [observe,he] using congrFun (Prod.mk.inj h).2 j

lemma CE_family [Fintype J] (F : Ω → J → X) :
    CE μ k F ≤ ∑ i, CE μ k (fun x => F x i) := by
  refine (CE_mono μ k _ _ ?_).trans (CE_family_aux μ k univ F)
  intro x y _ e
  funext j
  simpa [observe] using congrFun e j

def representative (f : Ω → X) (x : Ω) :=
  Classical.choose (show ∃ y, f y = f x from ⟨x,rfl⟩)

omit [Fintype Ω] in
lemma representative_eq (x y : Ω) : representative f x = representative f y ↔ f x = f y := by
  have he (z : Ω) : f (representative f z) = f z :=
    Classical.choose_spec (show ∃ w, f w = f z from ⟨z,rfl⟩)
  refine ⟨fun h => (he x).symm.trans ((congrArg f h).trans (he y)),fun h => ?_⟩
  unfold representative
  congr 1
  funext z
  rw [h]

end DiagonalDimension

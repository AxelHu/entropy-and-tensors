import ValuedHulls.Specialize

/-! At a maximizing labelling, each colour block spans the same omitted column
with coefficients in the valuation ring. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {B I K Γ : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
  [Field K] [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}
  {V : Pos B I → I → K[X]} {π : Equiv.Perm (Pos B I)} {σ : B × I → B}
  {n : ℕ} {a : Γ}

lemma replacement (V : Pos B I → I → K[X]) (π : Equiv.Perm (Pos B I)) (σ : B × I → B)
    (c : B) (x : B × I) :
    (array (paint (batch V π) σ)).cramer (tag c (V (π none))) x =
      score V ((Equiv.swap (some x) none).trans π) (Function.update σ x c) := by
  rw [Matrix.cramer_apply,score,volume]
  congr 1
  ext i y
  by_cases e : y = x
  · subst y
    simp [paint,batch]
  have h : (some y : Pos B I) ≠ some x := by simpa using e
  rw [Matrix.updateCol_ne e]
  simp [paint,batch,e,Equiv.swap_apply_of_ne_of_ne h]

def centered (ν : Valuation K Γ) (v : Pos B I → I → K) (π : Equiv.Perm (Pos B I))
    (σ : B × I → B) :=
  ∀ c, ∃ t : B × I → K, (∀ x, ν (t x) ≤ 1) ∧
    ∀ i, ∑ x ∈ slots σ c, v (π (some x)) i * t x = v (π none) i

lemma Peak.centered_at {v : Pos B I → I → K} (p : Peak ν (deform v) n a)
    (hw : σ ∈ winners ν (deform v) π n a) : centered ν v π σ := by
  intro c
  let V := deform v
  let M := array (paint (batch V π) σ)
  let R := tag c (V (π none))
  have ha : a ≤ height ν n M.det := mem_winners.mp hw
  have hl (x) : ∀ j < n, (M.cramer R x).coeff j = 0 := by
    unfold M R
    rw [replacement]
    exact p.low _ _
  have hu (x) : height ν n (M.cramer R x) ≤ height ν n M.det := by
    unfold M R
    rw [replacement]
    exact (p.high _ _).trans ha
  obtain ⟨t,ht,he⟩ := specialize M R (p.pos.trans_le ha) (p.low _ _) hl hu
  refine ⟨t,ht,?_⟩
  intro i
  rw [slots,Finset.sum_filter]
  have e := he (c,i)
  have eq (x) : (M (c,i) x).coeff 0 * t x =
      if σ x = c then v (π (some x)) i * t x else 0 := by
    by_cases ex : σ x = c
    · simp [M,paint,tag,batch,V,ex]
    simp [M,paint,tag,ex,Ne.symm ex]
  simp_rw [eq] at e
  refine Eq.trans ?_ (show (∑ x, if σ x = c then v (π (some x)) i * t x else 0) =
      v (π none) i by simpa [R,V,tag] using e)
  apply Finset.sum_congr rfl
  intro x _
  by_cases hh : σ x = c <;> simp [hh]

theorem many_centered (ν : Valuation K Γ) (v : Pos B I → I → K) :
    ∃ π : Equiv.Perm (Pos B I), ∃ F : Finset (B × I → B),
      (Fintype.card B).factorial ^ Fintype.card I ≤ #F ∧
      ∀ σ ∈ F, Balanced (Fintype.card I) σ ∧ centered ν v π σ := by
  obtain ⟨j,a,π,p,hw⟩ := peak_exists ν v
  refine ⟨π,_,p.many hw,fun σ hσ => ⟨?_,p.centered_at hσ⟩⟩
  apply balanced_large _ σ hσ
  simpa [height] using p.pos

#print axioms many_centered

end ValuedHulls

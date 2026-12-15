import ValuedHulls.DutchCheese

/-! At least one exchange with the omitted point is optimal inside every block. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {B I K Γ : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
  [Field K] [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}
  {v : Pos B I → I → K} {π : Equiv.Perm (Pos B I)}
  {n : ℕ} {a : Γ}

lemma Peak.alternate (p : Peak ν (deform v) n a)
    {σ : B × I → B} (hw : σ ∈ winners ν (deform v) π n a)
    (i : I) (hi : ∀ z, v z i = 1) (c : B) :
    ∃ x, σ x = c ∧ (winners ν (deform v)
      ((Equiv.swap (some x) none).trans π) n a).Nonempty := by
  let V := deform v
  let M := array (paint (batch V π) σ)
  let R := tag c (V (π none))
  have hl (x) : ∀ j < n, (M.cramer R x).coeff j = 0 := by
    unfold M R
    rw [replacement]
    exact p.low _ _
  have e : ∑ j, M (c,i) j * M.cramer R j = M.det * R (c,i) :=
    congrFun (Matrix.mulVec_cramer M R) (c,i)
  have he := congrArg (fun P : K[X] => P.coeff n) e
  dsimp only at he
  rw [finset_sum_coeff,mul_comm M.det,leading _ M.det (n:=n) (p.low π σ)] at he
  simp_rw [fun j => leading (M (c,i) j) (M.cramer R j) (hl j)] at he
  have hr : (R (c,i)).coeff 0 = 1 := by simp [R,V,tag,hi]
  rw [hr,one_mul] at he
  by_contra! h
  have ha : a ≤ ν (M.det.coeff n) := mem_winners.mp hw
  apply ha.not_gt
  rw [← he]
  apply ν.map_sum_lt p.pos.ne'
  intro x _
  by_cases hx : σ x = c
  · have hm : (M (c,i) x).coeff 0 = 1 := by simp [M,paint,batch,V,tag,hi,hx]
    rw [hm,one_mul]
    apply lt_of_not_ge
    intro h'
    refine Finset.Nonempty.ne_empty ?_ (h x hx)
    refine ⟨Function.update σ x c,mem_winners.mpr ?_⟩
    unfold M R at h'
    rw [replacement] at h'
    exact h'
  have hm : (M (c,i) x).coeff 0 = 0 := by simp [M,paint,tag,Ne.symm hx]
  rw [hm,zero_mul,ν.map_zero]
  exact p.pos

lemma Peak.roots (p : Peak ν (deform v) n a)
    (hw : (winners ν (deform v) π n a).Nonempty)
    (i : I) (hi : ∀ z, v z i = 1) :
    ∃ f : Option B → Equiv.Perm (Pos B I), Function.Injective (fun c => f c none) ∧
      ∀ c, (winners ν (deform v) (f c) n a).Nonempty := by
  obtain ⟨σ,hσ⟩ := hw
  choose x hx hm using p.alternate hσ i hi
  let f : Option B → Equiv.Perm (Pos B I) :=
    fun c => c.elim π (fun b => (Equiv.swap (some (x b)) none).trans π)
  have hu : Function.Injective x := Function.LeftInverse.injective (g:=σ) hx
  refine ⟨f,?_,?_⟩
  · rintro (_|b) (_|c) h <;> simp [f,hu.eq_iff] at *
    exact h
  rintro (_|b)
  · exact ⟨σ,hσ⟩
  exact hm b


end ValuedHulls

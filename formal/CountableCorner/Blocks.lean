import CountableCorner.Approximation

/-! Global cyclic charts: a family spans the component, and each generator
has a linear projector killing the others. This presents the component
as an internal direct sum of cyclic modules (zero terms allowed). -/
namespace CountableCorner
open LayerCriterion Submodule Finset Cardinal
noncomputable section
universe u
variable {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A] {e d : R}


structure Blocks (e : R) (A : Type u) [AddCommGroup A] [Module R A] where
  I : Type
  small : Countable I
  v : I → A
  cover : ∀ x : A, e • x ∈ span R (Set.range v)
  acts : ∀ i, e • v i = v i
  proj : I → Module.End R A
  fixes : ∀ i, proj i (v i) = v i
  kills : ∀ i j, i ≠ j → proj i (v j) = 0

lemma local_blocks (he : e*e=e) (b : Atlas (e • (LinearMap.id : Module.End R A))) :
    Nonempty (Blocks e A) := by
  let f := e • (LinearMap.id : Module.End R A)
  let v := f ∘ b.u
  have r (i : ℕ) : e • v i = v i := by
    change e • e • b.u i = e • b.u i
    rw [←mul_smul,he]
  let z (i j : ℕ) := if i = j then v j else 0
  have h (i j : ℕ) (a : R) (w : a • f (b.u j) = 0) : a • z i j = 0 := by
    unfold z
    split
    · exact w
    exact smul_zero _
  let q (i : ℕ) := b.extend (z i) (h i)
  have s (i j : ℕ) : q i (v j) = z i j := by
    have g : f (Finsupp.linearCombination R b.u
        (b.c (v j) - Finsupp.single j 1)) = 0 := by
      rw [map_sub,map_sub,b.synth,Finsupp.linearCombination_single,one_smul]
      exact sub_eq_zero.mpr (r j)
    have k := b.annihilate (z i) (h i) g
    rw [map_sub,Finsupp.linearCombination_single,one_smul,sub_eq_zero] at k
    exact k
  refine ⟨⟨ℕ,inferInstance,v,?_,r,q,fun i => by rw [s];exact if_pos rfl,
    fun i j n => by rw [s];exact if_neg n⟩⟩
  intro x
  rw [←Finsupp.range_linearCombination]
  refine ⟨b.c x,?_⟩
  rw [←combo_map]
  exact b.synth x

def Blocks.zero (R A : Type u) [CommRing R] [AddCommGroup A] [Module R A] :
    Blocks (0:R) A where
  I := Empty
  small := inferInstance
  v := fun _ => 0
  cover := fun x => by simp
  acts := fun i => i.elim
  proj := fun _ => 0
  fixes := fun i => i.elim
  kills := fun i => i.elim

end
end CountableCorner

import NullWindow.Spaces

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable [Fintype ι] (P : ι → Submodule K X)

def summation : (ι → X) →ₗ[K] X := ∑ i : ι, LinearMap.proj i

lemma addall (x : ι → X) : (summation (K:=K)) x = ∑ i, x i := by
  rw [summation,LinearMap.sum_apply]
  rfl

def family : Submodule K (ι → X) where
  carrier := {x | ∀ i, x i ∈ P i}
  zero_mem' := fun i => (P i).zero_mem
  add_mem' h g := fun i => (P i).add_mem (h i) (g i)
  smul_mem' a _ h := fun i => (P i).smul_mem a (h i)

def fibEquiv : family P ≃ₗ[K] (∀ i, P i) where
  toFun x i := ⟨x.val i,x.property i⟩
  invFun y := ⟨fun i => (y i).val,fun i => (y i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma family_sum : (family P).map summation = ⨆ i, P i := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [addall]
    exact Submodule.sum_mem _ (fun i _ => (le_iSup P i) (hx i))
  refine iSup_le fun i x hx => ⟨Pi.single i x,?_,?_⟩
  · intro j
    by_cases h : j = i
    · subst j; rw [Pi.single_eq_same]; exact hx
    rw [Pi.single_eq_of_ne h]
    exact (P j).zero_mem
  rw [addall]
  simp [Pi.single_apply]

/-- Dimension formula for a space of linear relations. -/
lemma family_count [FiniteDimensional K X] :
    finrank K ↥(family P ⊓ LinearMap.ker summation) + finrank K ↥(⨆ i, P i) =
      ∑ i, finrank K (P i) := by
  have he := FactorialThreshold.image_cost summation (family P)
  rw [family_sum,(fibEquiv P).finrank_eq,finrank_pi_fintype,add_comm] at he
  exact he


end BilinearMoments
end

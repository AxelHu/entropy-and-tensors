import BilinearMoments.Survive

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable (A : Submodule K (V →ₗ[K] X)) (B : Submodule K (V →ₗ[K] V →ₗ[K] X))

/-- A subspace of the first alternating prolongation, including characteristic two. -/
def Compatible : Prop := ∀ F ∈ B, ∀ x, F x ∈ A ∧ F x x = 0

variable {A B} (h : Compatible A B) (f : Fin N → V)

def ev (x : V) : (V →ₗ[K] V →ₗ[K] X) →ₗ[K] V →ₗ[K] X where
  toFun F := F x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include h in
lemma flip_zero (F : V →ₗ[K] V →ₗ[K] X) (hF : F ∈ B) (x y : V) (hy : F y = 0) :
    F x y = 0 := by
  have ht := (h F hF (x+y)).2
  rwa [map_add F,hy,add_zero,map_add,(h F hF x).2,zero_add] at ht

include h in
lemma pool_maps (hj : j < N) :
    (pool B f j).map (ev (K:=K) (X:=X) (f ⟨j,hj⟩)) ≤ pool A f (j+1) := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨(h F hF.1 _).1,?_⟩
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|he
  · rw [show i = ⟨j,hj⟩ from Fin.ext he]
    exact (h F hF.1 _).2
  exact flip_zero h F hF.1 _ _ (hF.2 i he)

lemma pool_next (hj : j < N) :
    pool B f j ⊓ LinearMap.ker (ev (K:=K) (X:=X) (f ⟨j,hj⟩)) = pool B f (j+1) := by
  apply le_antisymm
  · intro F hF
    refine ⟨hF.1.1,?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|he
    · rw [show i = ⟨j,hj⟩ from Fin.ext he]
      exact hF.2
    exact hF.1.2 _ he
  intro F hF
  exact ⟨⟨hF.1,fun i hi => hF.2 i (by omega)⟩,hF.2 ⟨j,hj⟩ (Nat.lt_succ_self _)⟩

include h in
lemma pool_zero (hj : pool A f j = ⊥) : pool B f j = ⊥ := by
  apply le_bot_iff.mp
  intro F hF
  rw [Submodule.mem_bot]
  apply LinearMap.ext
  intro x
  have hx : F x ∈ pool A f j := ⟨(h _ hF.1 x).1,
    fun i hi => flip_zero h _ hF.1 x _ (hF.2 _ hi)⟩
  rwa [hj,Submodule.mem_bot] at hx


end BilinearMoments
end

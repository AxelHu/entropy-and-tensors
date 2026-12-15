import BilinearMoments.Final

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable [FiniteDimensional K V] [FiniteDimensional K X]

/-- A nonzero alternating prolongation requires at least two
ordinary dimensions, in every characteristic. -/
lemma pair_needed {A : Submodule K (V →ₗ[K] X)} {B : Submodule K (V →ₗ[K] V →ₗ[K] X)}
    (h : Compatible A B) (hb : 0 < finrank K B) : 2 ≤ finrank K A := by
  obtain ⟨F,hF,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=B) (by
    intro he; rw [he,finrank_bot] at hb; omega)
  have he : ∃ x y, F x y ≠ 0 := by
    by_contra! hz
    exact hn (LinearMap.ext fun x => LinearMap.ext fun y => hz x y)
  obtain ⟨x,y,hxy⟩ := he
  let e : (V →ₗ[K] X) →ₗ[K] X := {
    toFun u := u y
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have h₁ : ⊥ < A ⊓ e.ker := by
    refine bot_lt_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr ⟨F y,?_,?_⟩)
    · exact ⟨(h _ hF y).1,(h _ hF y).2⟩
    · exact fun hz => hxy (flip_zero h F hF _ _ hz)
  have h₂ : A ⊓ e.ker < A := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro hz
    have hh : F x ∈ A ⊓ e.ker := hz.symm ▸ (h _ hF x).1
    exact hxy hh.2
  have h₃ := Submodule.finrank_lt_finrank_of_lt h₁
  have h₄ := Submodule.finrank_lt_finrank_of_lt h₂
  rw [finrank_bot] at h₃
  omega

lemma two_relations [Fintype ι] (U : Option ι → Submodule K (Dual K V))
    (hb : 0 < finrank K (exterior U)) : 2 ≤ finrank K (ordinary U) :=
  pair_needed (assembles U) (by rw [assemble_rank]; exact hb)


end BilinearMoments
end

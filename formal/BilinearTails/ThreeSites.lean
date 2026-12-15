import BilinearTails.RowPrice

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion
variable {F : Submodule K (Bi K V)} {A B C : Submodule K V}

/-- On the sum of two null sites their intersection is radical.
Intersect the third site with that sum before adjoining the radical. -/
abbrev forced (A B C : Submodule K V) := (A ⊓ B) ⊔ ((A ⊔ B) ⊓ C)

theorem three_silent (ha : ∀ L ∈ F, ZeroDiag L)
    (hA : silent F A) (hB : silent F B) (hC : silent F C) :
    silent F (forced A B C) := by
  intro L hl x hx y hy
  have rad (u : V) (hu : u ∈ A ⊓ B) (w : V) (hw : w ∈ A ⊔ B) :
      L u w = 0 := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add,hA L hl u hu.1 a ha,hB L hl u hu.2 b hb,add_zero]
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hy
  have h' : L v p = 0 := by rw [skew (ha L hl),rad p hp v hv.1,neg_zero]
  rw [map_add L,LinearMap.add_apply,map_add,map_add,h',hC L hl v hv.2 q hq.2,
    rad u hu p (Submodule.mem_sup_left hp.1),rad u hu q hq.1]
  simp

variable [FiniteDimensional K V]

theorem three_dim (hs : A ⊔ B ⊔ C = ⊤) :
    finrank K (forced A B C) + finrank K ↥(A ⊓ B ⊓ C) + finrank K V =
      finrank K A + finrank K B + finrank K C := by
  have he : (A ⊓ B) ⊓ ((A ⊔ B) ⊓ C) = A ⊓ B ⊓ C := by
    rw [← inf_assoc,inf_eq_left.mpr (show A ⊓ B ≤ A ⊔ B from inf_le_left.trans le_sup_left)]
  have ea := Submodule.finrank_sup_add_finrank_inf_eq A B
  have eb := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ B) C
  rw [hs,finrank_top] at eb
  have ec := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) ((A ⊔ B) ⊓ C)
  rw [he] at ec
  unfold forced
  omega

/-- All three conclusions are non-asymptotic. If the common
intersection exceeds its expected minimum by P, there is a forced
null space of codimension P and at most z P residual entries. -/
theorem triple (ha : ∀ L ∈ F, ZeroDiag L)
    (hA : silent F A) (hB : silent F B) (hC : silent F C)
    (hs : A ⊔ B ⊔ C = ⊤) (z : ℕ)
    (ea : finrank K A + z = finrank K V)
    (eb : finrank K B + z = finrank K V)
    (ec : finrank K C + z = finrank K V) :
    ∃ P : ℕ, 2 * P ≤ 3 * z ∧ finrank K ↥(A ⊓ B ⊓ C) + 3*z = finrank K V + P ∧
      finrank K (forced A B C) + P = finrank K V ∧
      silent F (forced A B C) ∧ finrank K F ≤ P * z := by
  have he := three_dim hs
  have hl := Submodule.finrank_mono
    (show A ⊓ B ⊓ C ≤ forced A B C from inf_le_left.trans le_sup_left)
  have hn := (forced A B C).finrank_le
  let P := finrank K V - finrank K (forced A B C)
  have hp : finrank K (forced A B C) + P = finrank K V := by unfold P; omega
  have hd := three_silent ha hA hB hC
  refine ⟨P,by omega,by omega,hp,hd,?_⟩
  let U : Fin 3 → Submodule K V := fun i => if i = 0 then A else if i = 1 then B else C
  have hu : iSup U = ⊤ := by
    apply top_unique
    rw [← hs]
    exact sup_le (sup_le (le_iSup U 0) (le_iSup U 1)) (le_iSup U 2)
  exact row_cost U z hu (by intro i;fin_cases i; exact ea.ge;exact eb.ge;exact ec.ge) ha
    (by intro i;fin_cases i <;> simp [U,hA,hB,hC]) hd hp.ge

end BilinearTails
end

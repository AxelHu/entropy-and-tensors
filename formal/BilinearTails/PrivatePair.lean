import BilinearTails.Reflection

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion
variable [FiniteDimensional K V]

lemma embed [FiniteDimensional K X] (h : finrank K V ≤ finrank K X) :
    ∃ f : V →ₗ[K] X, Injective f := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank h
  let L := Submodule.span K (Set.range v)
  have he : finrank K V = finrank K L := by
    unfold L; rw [finrank_span_eq_card hv,Fintype.card_fin]
  let e := LinearEquiv.ofFinrankEq V L he
  exact ⟨L.subtype.comp e.toLinearMap,Subtype.val_injective.comp e.injective⟩

/-- For S spanned by all but one site A, the dimensions not seen
by S force twice that much available scalar rank. -/
theorem pair_rank (S A : Submodule K V)
    (hs : S ⊔ A = ⊤) (hl : finrank K A ≤ finrank K S) :
    ∃ B : Bi K V, ZeroDiag B ∧ (∀ x ∈ S, ∀ y ∈ S, B x y = 0) ∧
      (∀ x ∈ A, ∀ y ∈ A, B x y = 0) ∧ 2 * finrank K (V ⧸ S) ≤ rk B := by
  have he : finrank K (V ⧸ S) ≤ finrank K (Dual K (V ⧸ A)) := by
    rw [Subspace.dual_finrank_eq]
    have ha := A.finrank_quotient_add_finrank
    have hb := S.finrank_quotient_add_finrank
    omega
  obtain ⟨g,hg⟩ := embed he
  let C : Bi K V := A.mkQ.dualMap.comp (g.comp S.mkQ)
  let B := C - C.flip
  have eq (x y : V) : B x y = g (S.mkQ x) (A.mkQ y) - g (S.mkQ y) (A.mkQ x) := rfl
  have ha : ZeroDiag B := fun x => by rw [eq,sub_self]
  refine ⟨B,ha,?_,?_,?_⟩
  · intro x hx y hy
    rw [eq,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).mpr hx,(Submodule.Quotient.mk_eq_zero S).mpr hy]
    simp
  · intro x hx y hy
    rw [eq,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero A).mpr hx,(Submodule.Quotient.mk_eq_zero A).mpr hy]
    simp
  have hz : ∀ x, B x ∈ (LinearMap.ker S.mkQ).dualAnnihilator → S.mkQ x = 0 := by
    intro x hx
    rw [Submodule.ker_mkQ,Submodule.mem_dualAnnihilator] at hx
    apply hg
    rw [map_zero]
    apply LinearMap.ext
    intro q
    obtain ⟨z,rfl⟩ := A.mkQ_surjective q
    obtain ⟨s,hs',a,ha',rfl⟩ := Submodule.mem_sup.mp (show z ∈ S ⊔ A by rw [hs];trivial)
    have e := hx s hs'
    rw [eq,show S.mkQ s = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hs',map_zero] at e
    rw [map_add,show A.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero A).mpr ha',add_zero]
    simpa using e
  have hb := half_rank ha hz
  rw [LinearMap.range_eq_top.mpr S.mkQ_surjective,finrank_top] at hb
  exact hb

end BilinearTails
end

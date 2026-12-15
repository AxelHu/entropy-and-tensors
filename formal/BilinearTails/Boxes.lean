import BilinearTails.Reflection

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

variable [FiniteDimensional K X] [FiniteDimensional K V]

abbrev Rect (K V X : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup X] [Module K X] := Submodule K (V →ₗ[K] X)

/-- Rank budget from a spanning collection of source columns and
a common target. -/
lemma inject_budget (A : Rect K V X) (D : Submodule K V) (Z : Submodule K X)
    (hout : ∀ B ∈ A, ∀ x, B x ∈ Z)
    (ht : ∀ B ∈ A, (∀ x ∈ D, B x = 0) → B = 0) :
    finrank K A ≤ finrank K D * finrank K Z := by
  let f : A →ₗ[K] (D →ₗ[K] Z) := {
    toFun := fun B => (B.val.domRestrict D).codRestrict Z (fun x => hout B.val B.2 x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hf : Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro B h
    apply Subtype.ext
    exact ht _ B.2 (fun x hx => congrArg Subtype.val (DFunLike.congr_fun h (⟨x,hx⟩:D)))
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rwa [finrank_linearMap] at h

omit [FiniteDimensional K X] [FiniteDimensional K V] in
def restrictRows (D : Submodule K V) : (V →ₗ[K] X) →ₗ[K] (D →ₗ[K] X) where
  toFun B := B.domRestrict D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rows_budget (A : Rect K V X) (D : Submodule K V) (Z : Submodule K X)
    (hout : ∀ B ∈ A, ∀ x, B x ∈ Z) :
    finrank K (A.map (restrictRows D)) ≤ finrank K D * finrank K Z := by
  have h := inject_budget (A.map (restrictRows D)) ⊤ Z (by
    rintro _ ⟨B,hB,rfl⟩ x
    exact hout B hB x) (by
      intro B _ hb
      apply LinearMap.ext
      exact fun x => hb x trivial)
  rwa [finrank_top] at h

lemma dual_budget (A : Rect K V X) (T : Submodule K (Dual K V)) (Z : Submodule K X)
    (hout : ∀ B ∈ A, ∀ x, B x ∈ Z)
    (hin : ∀ B ∈ A, (LinearMap.ker B).dualAnnihilator ≤ T) :
    finrank K A ≤ finrank K T * finrank K Z := by
  obtain ⟨D,hD⟩ := T.dualCoannihilator.exists_isCompl
  have he : finrank K D = finrank K T := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T.dualCoannihilator D
    rw [hD.sup_eq_top,hD.inf_eq_bot,finrank_top,finrank_bot] at h
    have h' := Subspace.finrank_add_finrank_dualCoannihilator_eq T
    omega
  rw [← he]
  apply inject_budget A D Z hout
  intro B hB hz
  ext x
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ T.dualCoannihilator ⊔ D by rw [hD.sup_eq_top];trivial)
  have hh : u ∈ (LinearMap.ker B).dualAnnihilator.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator] at hu ⊢
    exact fun g hg => hu g (hin B hB hg)
  rw [Subspace.dualAnnihilator_dualCoannihilator_eq] at hh
  rw [map_add,show B u = 0 from hh,hz v hv,add_zero]
  rfl

end BilinearTails
end

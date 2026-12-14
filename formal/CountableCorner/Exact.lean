import CountableCorner.Complete
import CountableCorner.Radical
import CountableCorner.FromBaer

/-! Exact intrinsic characterization of the countable corner test. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}

def CountablySelfInjective (R : Type u) [CommRing R] : Prop :=
  ∀ I : Ideal R, CG I → ∀ f : I →ₗ[R] R, ∃ t : R, ∀ x : I, x.val*t = f x

lemma baer_iff : Baer R ↔ CountablySelfInjective R := by
  constructor
  · intro h I c f
    have a : CG (⊤ : Submodule R I) := by
      obtain ⟨b,rfl⟩ := c
      let J := span R (Set.range b)
      let g : ℕ → J := fun n => ⟨b n,subset_span (Set.mem_range_self n)⟩
      refine ⟨g,?_⟩
      apply Submodule.map_injective_of_injective J.subtype_injective
      rw [map_span,Submodule.map_top,range_subtype,←Set.range_comp]
      rfl
    let g := I.subtype.prod f
    have k := a.map g
    rw [Submodule.map_top] at k
    have d : GraphLike g.range := by
      rintro _ ⟨y,rfl⟩ z
      have t : y = 0 := Subtype.ext z
      exact (show f y = 0 by rw [t,map_zero])
    obtain ⟨t,v⟩ := h _ k d
    exact ⟨t,fun x => v (g x) ⟨x,rfl⟩⟩
  intro h U c d
  let g := (LinearMap.fst R R R).comp U.subtype
  let l := (LinearMap.snd R R R).comp U.subtype
  have u : Function.Injective g := by
    intro x y e
    exact Subtype.ext (Prod.ext e (sub_eq_zero.mp (d _ (U.sub_mem x.property y.property)
      (sub_eq_zero.mpr e))))
  let E := LinearEquiv.ofInjective g u
  have k : CG g.range := by
    unfold g
    rw [LinearMap.range_comp,range_subtype]
    exact c.map _
  obtain ⟨t,v⟩ := h g.range k (l.comp E.symm.toLinearMap)
  refine ⟨t,fun z hz => ?_⟩
  let x : U := ⟨z,hz⟩
  have e := v (E x)
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at e
  exact e

theorem intrinsic (R : Type u) [CommRing R] : Test R ℵ₀ ↔
    CountablySelfInjective R ∧ (∃ p : R, Ideal.span {p} = nilradical R) ∧
      {I : Ideal R | I ≤ nilradical R}.Finite := by
  constructor
  · intro h
    exact ⟨baer_iff.mp (baer_of_test h),(local_data h).nil,(local_data h).small⟩
  rintro ⟨h,p,f⟩
  exact (countable R).mpr (Intrinsic.localData ⟨baer_iff.mpr h,p,f⟩)

#print axioms intrinsic
end
end CountableCorner

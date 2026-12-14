import LayerCriterion.Quotient
import LayerCriterion.Telescope

/-! Induction on generators, valid without localizing the sources or target. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

variable {ι D C W : Type*} [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
    [AddCommGroup W] [Module R W]
    {f : D →ₗ[R] C} {T : MultilinearMap R (fun _ : ι => D) W}

lemma fewer [DecidableEq C] {S : Finset C} (gen : span R (S : Set C) = ⊤)
    {a : C} (ha : a ∈ S) :
    ∃ U : Finset (C ⧸ (R ∙ a)), U.card < S.card ∧ span R (U : Set (C ⧸ (R ∙ a))) = ⊤ := by
  classical
  let q := (R ∙ a).mkQ
  refine ⟨(S.erase a).image q, lt_of_le_of_lt card_image_le (card_erase_lt_of_mem ha),?_⟩
  rw [← Finset.insert_erase ha,Finset.coe_insert] at gen
  have h := congrArg (Submodule.map q) gen
  have z : q a = 0 := by
    rw [show q = (R ∙ a).mkQ from rfl,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton_self _
  rw [map_span,Set.image_insert_eq,z,span_insert_zero,Submodule.map_top,LinearMap.range_eq_top.mpr
    ((R ∙ a).mkQ_surjective)] at h
  rwa [Finset.coe_image]

lemma iterate [Fintype ι] (hm : m.IsPrime)
    (h : (Module.FinitePresentation R C ∧ ChainAt m) ∨ Profile.Resolves m)
    (sur : Function.Surjective f) (hT : Layer (fun _ => f) T)
    (n : ℕ) (S : Finset C) (gen : span R (S : Set C) = ⊤) (card : S.card = n) :
    ∃ t ∉ m, t • T ∈ Slices W (fun _ => f) := by
  classical
  haveI := hm
  induction n using Nat.strong_induction_on generalizing C T with
  | h n ih =>
    by_cases e : S.Nonempty
    · obtain ⟨L,a,ha,s,ns,good⟩ := functional hm h S e gen
      obtain ⟨v,rfl⟩ := sur a
      obtain ⟨P,hP⟩ := substitute L s v hT univ
      have cut := cut_layer L s v hT good P hP
      obtain ⟨U,hU,gU⟩ := fewer gen ha
      let q := (R ∙ f v).mkQ
      have sur' : Function.Surjective q := (R ∙ f v).mkQ_surjective
      have h' : (Module.FinitePresentation R (C ⧸ (R ∙ f v)) ∧ ChainAt m) ∨
          Profile.Resolves m := by
        rcases h with ⟨e,h⟩|h
        · haveI := e
          exact .inl ⟨Module.finitePresentation_of_surjective q sur' (by
            dsimp [q];rw [Submodule.ker_mkQ];exact fg_span_singleton _),h⟩
        · exact .inr h
      obtain ⟨t,nt,tP⟩ := ih U.card (by rwa [← card]) (f := q.comp f)
        h' (sur'.comp sur) cut U gU rfl
      refine ⟨t*s^Fintype.card ι,hm.mul_notMem nt
        (m.primeCompl.pow_mem ns _),?_⟩
      have tp : t • P ∈ Slices W (fun _ => f) :=
        slices_le (g := fun _ => q.comp f) (by intro i x hx;rw [LinearMap.comp_apply,hx,map_zero]) tP
      have u := (Slices W (fun _ => f)).smul_mem t (telescope L s v hT univ P hP)
      rw [smul_sub] at u
      rw [mul_smul, ← sub_sub_cancel (t • P) (t • _)]
      exact sub_mem tp u
    · have zeroC (a : C) : a = 0 := by
        simp [Finset.not_nonempty_iff_eq_empty.mp e] at gen
        have z : a ∈ (⊥ : Submodule R C) := by rw [gen];exact mem_top
        simpa using z
      have z : T = 0 := by
        ext x
        simpa using hT 1 x (fun i => by rw [zeroC (f _),smul_zero])
      exact ⟨1,m.primeCompl.one_mem,by rw [z,smul_zero];exact zero_mem _⟩

end
end LayerCriterion

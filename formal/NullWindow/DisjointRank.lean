import NullWindow.Spaces
import NullWindow.Reserve

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable [FiniteDimensional K W] {u b : ℕ}

lemma inner_space (R : Submodule K W) (hu : u ≤ finrank K R) :
    ∃ E : Submodule K W, E ≤ R ∧ finrank K E = u := by
  obtain ⟨E,_,hd⟩ := extend_subspace (⊥ : Submodule K R) (by simp) hu
  exact ⟨E.map R.subtype,R.map_subtype_le E,(R.finrank_map_subtype_eq E).trans hd⟩

lemma disjoint_rank (R E : Submodule K W) (hb : b ≤ finrank K (R.map E.mkQ)) :
    ∃ F : Submodule K W, F ≤ R ∧ Disjoint E F ∧ finrank K F = b := by
  obtain ⟨D,hD⟩ := (E.comap R.subtype).exists_isCompl
  let T := D.map R.subtype
  have hd : Disjoint E T := by
    apply Submodule.disjoint_def.mpr
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := h
    have he : y = 0 := Submodule.disjoint_def.mp hD.disjoint y hx hy
    rw [he,map_zero]
  have hc : R.map E.mkQ ≤ T.map E.mkQ := by
    rintro _ ⟨x,hx,rfl⟩
    have hy : (⟨x,hx⟩ : R) ∈ (E.comap R.subtype) ⊔ D := by rw [hD.sup_eq_top];trivial
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hy
    refine ⟨R.subtype b,⟨b,hb,rfl⟩,?_⟩
    have he : R.subtype a + R.subtype b = x := congrArg Subtype.val hab
    have hz : E.mkQ (R.subtype a) = 0 := (Submodule.Quotient.mk_eq_zero E).mpr ha
    rw [←he,map_add,hz,zero_add]
  obtain ⟨F,hF,hf⟩ := inner_space T
    (hb.trans ((Submodule.finrank_mono hc).trans (T.finrank_map_le E.mkQ)))
  exact ⟨F,hF.trans (R.map_subtype_le D),hd.mono_right hF,hf⟩

lemma preimage_dim (E : Submodule K W) (T : Submodule K (W ⧸ E)) :
    finrank K (T.comap E.mkQ) = finrank K T + finrank K E := by
  have h := image_cost E.mkQ (T.comap E.mkQ)
  have he : E ≤ T.comap E.mkQ := fun x hx => by
    rw [Submodule.mem_comap,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero E).mpr hx]
    exact T.zero_mem
  rw [Submodule.map_comap_eq_of_surjective E.mkQ_surjective,
    Submodule.ker_mkQ,inf_eq_right.mpr he] at h
  exact h.symm

variable [FiniteDimensional K V] {A S : Submodule K V} {P : V →ₗ[K] W}

lemma fixed_axis (hv : finrank K W = r) (ha : cod A = r) (hs : cod S = u) (hAS : A ≤ S)
    (hon : ∀ y, ∃ x ∈ S, P x = y) :
    ∃ E : Submodule K W, E ≤ A.map P ∧ finrank K E = u := by
  have ht : S.map P = ⊤ := top_unique fun x _ => hon x
  have h1 := image_cost P S
  rw [ht,finrank_top] at h1
  have h2 := image_cost P A
  have h3 := Submodule.finrank_mono (inf_le_inf_right P.ker hAS)
  have h4 := cod_add S
  have h5 := cod_add A
  exact inner_space _ (by omega)


end NullWindow
end

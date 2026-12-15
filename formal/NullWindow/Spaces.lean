import NullWindow.Axis

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable [FiniteDimensional K V]

lemma annihilator_cod (A : Submodule K V) : cod A.dualAnnihilator = finrank K A := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  have h' := cod_add A.dualAnnihilator
  have he : finrank K (Dual K V) = finrank K V := by
    unfold Dual
    rw [finrank_linearMap,finrank_self,mul_one]
  omega

lemma extend_subspace (A : Submodule K V) (hd : finrank K A ≤ d) (hv : d ≤ finrank K V) :
    ∃ B : Submodule K V, A ≤ B ∧ finrank K B = d := by
  induction d,hd using Nat.le_induction with
  | base => exact ⟨A,le_rfl,rfl⟩
  | succ d _ ih =>
    obtain ⟨B,hB,he⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := B.exists_of_finrank_lt (by omega)
    have hn : x ∉ B := by simpa using hx 1 one_ne_zero
    refine ⟨axis B x,hB.trans le_sup_left,?_⟩
    have h1 := axis_dim hn
    have h2 := cod_add B
    have h3 := cod_add (axis B x)
    omega

abbrev Planes (K V : Type) [Field K] [AddCommGroup V] [Module K V] (a : ℕ) :=
  {A : Submodule K V // finrank K A = a}

variable [Finite K]

lemma upper_spaces {I : Type} (H : I → Submodule K V) (T : Submodule K V)
    (hi : Injective H) (hT : ∀ i, H i ≤ T) (hA : ∀ i, finrank K (H i) = a)
    (ha : a ≤ finrank K T) :
    Nat.card I ≤ Nat.card K ^ ((finrank K T - a)*a+a) := by
  let P (i : I) := (H i).dualAnnihilator
  have hp : Injective P := by
    intro x y e
    exact hi (le_antisymm (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp e.ge)
      (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp e.le))
  have h := kernel_bound (A := T.dualAnnihilator) P hp
    (fun i => Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (hT i))
    (fun i => (annihilator_cod _).trans (hA i))
  rw [annihilator_cod] at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.card_pos (α := K)) (a*a))
  rw [←pow_add,add_right_comm,←add_mul,Nat.sub_add_cancel ha]
  exact h

lemma lower_spaces (hn : finrank K V = a+r) :
    Nat.card K ^ (a*r) ≤ Nat.card (Planes K V a) := by
  let U := Fin a → K
  let W := Fin r → K
  have hu : finrank K U = a := by unfold U;rw [finrank_pi,Fintype.card_fin]
  have hw : finrank K W = r := by unfold W;rw [finrank_pi,Fintype.card_fin]
  let e : (U × W) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_prod,hu,hw,hn])
  let f (u : U →ₗ[K] W) : Planes K V a := ⟨u.graph.map e.toLinearMap, by
    rw [e.finrank_map_eq,LinearMap.graph_eq_range_prod,LinearMap.finrank_range_of_inj
      (show Injective (LinearMap.id.prod u) from fun _ _ h => congrArg Prod.fst h),hu]⟩
  have hf : Injective f := by
    intro x y h
    have he : x.graph = y.graph :=
      Submodule.map_injective_of_injective e.injective (congrArg Subtype.val h)
    apply LinearMap.ext
    intro v
    have hv : (v,x v) ∈ y.graph := he ▸ (x.mem_graph_iff _).mpr rfl
    exact (y.mem_graph_iff _).mp hv
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite (Submodule K V) := Finite.of_injective _ (SetLike.coe_injective :
    Injective (SetLike.coe : Submodule K V → Set V))
  have h := Nat.card_le_card_of_injective f hf
  rwa [count_maps,hu,hw] at h


end NullWindow
end

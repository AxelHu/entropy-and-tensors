import FactorialThreshold.PairLift

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


lemma nested_loss (L : Submodule K (Alt K V 2)) (S : Submodule K V) (U : Submodule K S) :
    lost S L + lost U (residue S L) ≤ lost (U.map S.subtype) L := by
  let J := U.map S.subtype
  let p := (restrict2 U).comp (restrict2 S)
  have hi : p.ker ≤ (restrict2 J).ker := by
    intro f hf
    change restrict2 J f = 0
    apply AlternatingMap.ext
    intro v
    have h (i : Fin 2) : ∃ x : U, (x.val : V) = (v i : V) := by
      obtain ⟨s,hs,he⟩ := (v i).property
      exact ⟨⟨s,hs⟩,he⟩
    choose x hx using h
    have he : J.subtype ∘ v = S.subtype ∘ U.subtype ∘ x := funext fun i => (hx i).symm
    change f (J.subtype ∘ v) = 0
    rw [he]
    exact DFunLike.congr_fun (show p f = 0 from hf) x
  have h1 := lost_eq S L
  have h2 := lost_eq U (residue S L)
  have h3 := image_cost p L
  have h4 : L.map p = residue U (residue S L) := Submodule.map_comp ..
  rw [h4] at h3
  have h5 := Submodule.finrank_mono (inf_le_inf_left L hi)
  change _ ≤ finrank K ↥(L ⊓ (restrict2 J).ker)
  omega

lemma thicken [Finite K] (hm : finrank K L ≤ a*u) (S : Submodule K V) :
    ∃ J ≤ S, cod J ≤ cod S + u ∧ Cap (residue J L) a := by
  by_cases ha : a = 0
  · have hl : finrank K L = 0 := by rw [ha,zero_mul] at hm;omega
    refine ⟨S,le_rfl,by omega,?_⟩
    intro U
    have := lost_eq S L
    have := lost_eq U (residue S L)
    omega
  letI : Finite V := Module.finite_of_finite K
  letI : Finite (Submodule K V) :=
    Finite.of_injective (fun A : Submodule K V => (A : Set V)) SetLike.coe_injective
  letI := Fintype.ofFinite (Submodule K V)
  let F := univ.filter fun A => A ≤ S
  have hs (A) (hA : A ≤ S) : A ∈ F := mem_filter.mpr ⟨mem_univ _,hA⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image F (fun J => lost J L + a*finrank K J)
    ⟨S,hs S le_rfl⟩
  have hj := (mem_filter.mp hJ).2
  refine ⟨J,hj,?_,?_⟩
  · have h1 := hmax S (hs S le_rfl)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
    nlinarith only [h1,lost_eq J L,Nat.zero_le (finrank K (residue J L)),hm,Nat.zero_le (lost S L),
      congrArg (a * ·) (cod_add S),congrArg (a * ·) (cod_add J)]
  intro U
  have h1 := hmax _ (hs _ ((J.map_subtype_le U).trans hj))
  rw [Submodule.finrank_map_subtype_eq] at h1
  nlinarith only [h1,nested_loss L J U,congrArg (a * ·) (cod_add U)]


end FactorialThreshold
end

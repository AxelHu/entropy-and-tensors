import CommutingGraph.Inside

/-! Every retained model is a scaled genuine finite-group test. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

variable [Fintype V] {J N : Subgroup H} {Q : Type*} [Group Q] [Fintype Q]
variable {π : J →* Q}

omit [Fintype H] [Fintype Q] [Fintype V] [DecidableEq V] in
lemma quotient_holds (hπ : π.ker = N.subgroupOf J) (E : Finset (V × V)) (f : V → J) :
    holds N E (fun i => (f i).val) ↔ holds ⊥ E (π.compLeft V f) := by
  simp only [holds,MonoidHom.compLeft_apply,Function.comp_apply,mem_bot,
    ←map_commutatorElement,←MonoidHom.mem_ker,hπ,Subgroup.mem_subgroupOf]
  rfl

omit [Fintype H] [Fintype Q] [Fintype V] [DecidableEq V] in
lemma push_labels (hπ : Function.Surjective π) (V : Type*) :
    Function.Surjective (π.compLeft V) := by
  intro g
  choose f hf using (fun i => hπ (g i))
  exact ⟨f,funext hf⟩

lemma quotient_mean (hπ : π.ker = N.subgroupOf J) (hp : Function.Surjective π)
    (E : Finset (V × V)) :
    mass J N ∅ E = density Q E / (J.index ^ Fintype.card V * size N ^ E.card) := by
  let g (f : V → H) : ℝ := if holds N E f then (size N)⁻¹ ^ E.card else 0
  have hw (f : V → H) : weight J N ∅ E f = if inside J f then g f else 0 := by
    by_cases hi : inside J f <;> simp [g,weight,valid,holds,hi]
  have he : (𝔼 f : V → J, g (fun i => (f i).val)) = density Q E / size N ^ E.card := by
    rw [density,←push_mean (push_labels hp V),Finset.expect_div]
    refine Finset.expect_congr rfl fun f _ => ?_
    unfold g
    simp only [quotient_holds hπ,inv_pow]
    split <;> simp
  simp only [mass,hw]
  rw [inside_mean J g,he,div_div,mul_comm (size N ^ E.card)]

omit [Fintype H] in
lemma normalized (h : stable J N) (hn : N ≤ J) : (N.subgroupOf J).Normal :=
  (normal_subgroupOf_iff hn).mpr fun x g hx hg => h g hg x hx

theorem model_eq (h : stable J N) (hn : N ≤ J) (E : Finset (V × V)) :
    letI := normalized h hn
    mass J N ∅ E = density (J ⧸ N.subgroupOf J) E /
      (J.index ^ Fintype.card V * (Nat.card N:ℝ) ^ E.card) := by
  letI := normalized h hn
  simpa only [size,cells_card] using
    quotient_mean (QuotientGroup.ker_mk' (N.subgroupOf J)) (QuotientGroup.mk'_surjective _) E

end CommutingGraph

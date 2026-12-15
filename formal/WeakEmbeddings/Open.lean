import WeakEmbeddings.Identification

/-! The open set condition needs only one probe at every cut. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {Y : Set F} {p q : Sim F} {s : ℝ}


def OpenCondition (ψ : A → Sim F) : Prop :=
  ∃ O : Set F, IsOpen O ∧ O.Nonempty ∧ (∀ i, Set.MapsTo (ψ i).act O O) ∧ Separate ψ O

lemma cut_disjoint {O : Set F} (hm : ∀ i, Set.MapsTo (ψ i).act O O)
    (hd : Separate ψ O) {u v : List A} (hu : Cut ψ s u) (hv : Cut ψ s v)
    (hne : u ≠ v) {x y : F} (hx : x ∈ O) (hy : y ∈ O) :
    (word ψ u).act x ≠ (word ψ v).act y := by
  induction u generalizing s v with
  | nil =>
    cases v with
    | nil => exact (hne rfl).elim
    | cons j v => exact (hv.1.not_ge hu).elim
  | cons i u ih =>
    cases v with
    | nil => exact (hu.1.not_ge hv).elim
    | cons j v =>
      rw [word_act_cons,word_act_cons]
      by_cases he : i = j
      · subst j
        exact fun eq => ih hu.2 hv.2 (by simpa using hne) ((ψ i).inj eq)
      exact hd i j he _ (word_maps ψ hm u hx) _ (word_maps ψ hm v hy)

lemma OpenCondition.probe (h : OpenCondition ψ) :
    ∃ z : F, ∃ δ > (0 : ℝ), CutProbes ψ {z} δ := by
  obtain ⟨O,ho,⟨z,hz⟩,hm,hd⟩ := h
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp ho z hz
  refine ⟨z,δ,hδ,?_⟩
  intro s _ _ u v hu hv hn
  refine ⟨z,mem_singleton_self _,?_⟩
  by_contra! h
  have hx := hb (Metric.mem_ball.mpr ((dist_comm _ _).trans_lt h))
  exact cut_disjoint hm hd hu hv (fun e => hn (congrArg _ e)) hx hz (Sim.act_back _ _)

end WeakEmbeddings

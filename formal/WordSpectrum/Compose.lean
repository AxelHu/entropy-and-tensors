import WordSpectrum.Symbols

/-! Direct sums and common changes of coordinates within a permutation-operator image. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d : ℕ} {A X Y : Type} [AddCommGroup A] [AddCommGroup X] [AddCommGroup Y]

lemma generated_mul {c : Symbol d} {μ ν : Law A}
    (hμ : μ ∈ generated c A) (hν : ν ∈ generated c A) : μ*ν ∈ generated c A := by
  obtain ⟨X,f,hf,rfl⟩ := hμ
  obtain ⟨Y,g,hg,rfl⟩ := hν
  let e : (Fin d → X.obj × Y.obj) ≃ (Fin d → X.obj) × (Fin d → Y.obj) :=
    ⟨fun x => (fun i => (x i).1,fun i => (x i).2),
      fun w i => (w.1 i,w.2 i),fun _ => rfl,fun _ => rfl⟩
  have he : law (applySymbol c (join f g)) = law (applySymbol c f) * law (applySymbol c g) := by
    rw [←law_product]
    apply law_equiv e
    intro x
    simp [applySymbol,join,smul_add,Finset.sum_add_distrib,e,Function.comp_def]
  rw [←he]
  exact generated_mem c (join_multi hf hg)

lemma output_mul {c : Symbol d} {μ ν : Law A}
    (hμ : μ ∈ output c A) (hν : ν ∈ output c A) : μ*ν ∈ output c A := by
  have hm : MapsTo (fun p : Law A × Law A => p.1*p.2) (generated c A ×ˢ generated c A)
      (generated c A) := fun _ hp => generated_mul hp.1 hp.2
  have h := hm.closure continuous_mul
  rw [closure_prod_eq] at h
  exact @h (μ,ν) ⟨hμ,hν⟩

def allSlots (d : ℕ) (π : X →+ Y) := push (fun _ : Fin d => π)

lemma pull_multi (π : X →+ Y) {f : (Fin d → Y) → A} (hf : Multi f) :
    Multi (f ∘ allSlots d π) := by
  intro i x y z
  simp only [allSlots,Function.comp_apply,push_input,map_add,hf i _ _ _]

lemma pull_law (c : Symbol d) [Fintype X] [Fintype Y] (π : X →+ Y)
    (hπ : Function.Surjective π) (f : (Fin d → Y) → A) :
    law (applySymbol c (f ∘ allSlots d π)) = law (applySymbol c f) :=
  law_pullback (allSlots d π) (push_surjective fun _ => hπ) (applySymbol c f)

end WordSpectrum

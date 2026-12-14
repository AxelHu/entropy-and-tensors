import WordSpectrum.Products

/-! Integral permutation operators on multilinear forms, in every characteristic. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

abbrev Symbol (d : ℕ) := Equiv.Perm (Fin d) → ℤ

variable {d : ℕ} {A B X : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X]

def applySymbol (c : Symbol d) (f : (Fin d → X) → A)
    (x : Fin d → X) := ∑ σ, c σ • f (x ∘ σ)

def generated (c : Symbol d) (A : Type) [AddCommGroup A] : Set (Law A) :=
  {μ | ∃ (W : Alphabet) (f : (Fin d → W.obj) → A),
    Multi f ∧ law (applySymbol c f) = μ}

def output (c : Symbol d) (A : Type) [AddCommGroup A] := closure (generated c A)

lemma apply_multi (c : Symbol d) {f : (Fin d → X) → A}
    (hf : Multi f) : Multi (applySymbol c f) := by
  intro i x y z
  have he (σ : Equiv.Perm (Fin d)) (a : Fin d → X) :
      (input i x a) ∘ σ = input (σ.symm i) (x ∘ σ) (a ∘ σ) := by
    funext j
    simp [input,Equiv.symm_apply_eq]
  have ha (σ : Equiv.Perm (Fin d)) : (y+z) ∘ σ = y ∘ σ + z ∘ σ := rfl
  simp only [applySymbol,he,ha,hf _ _ _ _,smul_add,Finset.sum_add_distrib]

lemma generated_mem (c : Symbol d) [Fintype X] {f : (Fin d → X) → A} (hf : Multi f) :
    law (applySymbol c f) ∈ generated c A := ⟨{obj:=X},f,hf,rfl⟩

lemma generated_sub (c : Symbol d) : generated c A ⊆ genuine (Fin d) A := by
  rintro _ ⟨X,f,hf,rfl⟩
  exact mem_genuine (apply_multi c hf)

lemma output_sub (c : Symbol d) : output c A ⊆ laws (Fin d) A :=
  closure_mono (generated_sub c)

omit [AddCommGroup X] in
lemma apply_forward (c : Symbol d) (π : A →+ B) (f : (Fin d → X) → A) (x : Fin d → X) :
    applySymbol c (π ∘ f) x = π (applySymbol c f x) := by
  simp [applySymbol,map_zsmul]

lemma generated_forward (c : Symbol d) (π : A →+ B) :
    MapsTo (forward π) (generated c A) (generated c B) := by
  rintro _ ⟨X,f,hf,rfl⟩
  have h : Multi (π ∘ f) := by
    intro i x y z; simp only [Function.comp_apply,hf i x y z,map_add]
  have he : applySymbol c (π ∘ f) = π ∘ applySymbol c f :=
    funext (apply_forward c π f)
  change law (π ∘ applySymbol c f) ∈ _
  rw [← he]
  exact generated_mem c h

lemma output_forward (c : Symbol d) (π : A →+ B) :
    MapsTo (forward π) (output c A) (output c B) :=
  (generated_forward c π).closure (continuous_forward π)

end WordSpectrum

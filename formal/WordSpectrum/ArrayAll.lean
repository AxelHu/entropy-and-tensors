import WordSpectrum.Diagonal

/-! Flexibility in the finite enumeration of the transposed grid. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p k : ℕ}

abbrev grid (k : ℕ) (X : Type) [Fintype X] : Fintype (Fin k → Fin k → X) := inferInstance

lemma generated_array_all [NeZero p] {X : Type} [AddCommGroup X] [Fintype X]
    {f : (Fin k → X) → ZMod p} (hf : Multi f)
    (c : Symbol k) (D : Fintype (Fin k → Fin k → X)) :
    @law _ _ _ D (test (array p c) f) ∈ generated c (ZMod p) := by
  rw [Subsingleton.elim D (grid k X)]
  exact generated_array (p:=p) (d:=k) (X:=X) (f:=f) c hf


end WordSpectrum

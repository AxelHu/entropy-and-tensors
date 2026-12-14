import WordSpectrum.Line
import WordSpectrum.Probe

/-! The closed scalar probe interval maps into laws of all realizations of its tests. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p d : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma line_from_tests (hd : 0 < d) (a : Template p d ι) (S : Set (Law (ZMod p)))
    (hs : ∀ (W : Alphabet) (f : (Fin d → W.obj) → ZMod p),
      Multi f → law (test a f) ∈ S) :
    MapsTo (Prime.line p) (closure (kronecker a)) (closure S) := by
  have h : MapsTo (Prime.line p) (kronecker a) S := by
    rintro _ ⟨X,f,hf,rfl⟩
    rw [←probe_line hd a hf]
    exact hs X f hf
  exact h.closure (Prime.line_continuous p)

end WordSpectrum

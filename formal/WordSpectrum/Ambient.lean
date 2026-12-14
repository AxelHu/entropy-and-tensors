import PrimitiveInverse

/-! Scalar observations compatible with arbitrary reindexing. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {κ ι A : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  [AddCommGroup A] [Fintype A] {p : ℕ} [NeZero p]

lemma admissible (χ : AddChar A ℂ) {X : κ → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, Fintype (X i)] {f : (∀ i, X i) → A} (hf : ∀ i, LinearAt (input i) f)
    (e : ι ≃ κ) : bias χ f ∈ phases ι :=
  phases_mem χ (genuine_reindex e (mem_genuine hf))

lemma admissible_mod {X : κ → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, Fintype (X i)] {f : (∀ i, X i) → ZMod p} (hf : ∀ i, LinearAt (input i) f)
    (e : ι ≃ κ) : bias ZMod.stdAddChar f ∈ phases ι :=
  @admissible κ ι (ZMod p) _ _ _ _ _ (ZMod.fintype p) ZMod.stdAddChar X _ _ f hf e

end WordSpectrum

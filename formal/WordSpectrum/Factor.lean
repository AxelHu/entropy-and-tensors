import WordSpectrum.Push
import WordSpectrum.Abelian
import WordSpectrum.Templates

/-! One and the same abelian input quotient realizes the complete observed law. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {n : ℕ} {G A : Type} [Group G] [AddCommGroup A]
    {f : (Fin n → G) → A}

lemma Separate.model (hf : Separate f) :
    ∃ g : (Fin n → Additive (Abelianization G)) → A, Multi g ∧
      ∀ x, g (spread n ab x) = f x := by
  let h := spread_surj (ab_surj (G:=G)) n
  let g := f ∘ Function.surjInv h
  have e : ∀ x, g (spread n ab x) = f x := by
    intro x
    exact hf.factor _ _ (congrFun (Function.surjInv_eq h _))
  refine ⟨g,?_,e⟩
  intro i x y z
  obtain ⟨x,rfl⟩ := h x
  obtain ⟨y,rfl⟩ := h y
  obtain ⟨z,rfl⟩ := h z
  rw [←spread_mul ab_mul,←spread_input,←spread_input,←spread_input,e,e,e,hf i x y z]

lemma Separate.genuine [Fintype G] (hf : Separate f) :
    law f ∈ genuine (Fin n) A := by
  letI : Fintype (Additive (Abelianization G)) :=
    Fintype.ofSurjective _ ab_surj
  obtain ⟨g,h,e⟩ := hf.model
  have he : g ∘ spread n ab = f := funext e
  rw [←he,spread_law ab_surj ab_mul]
  exact mem_genuine h

end WordSpectrum

import WordSpectrum.Symbols
import BiasRigidity.Output

/-! A common input group calls for the intersection of all the slot radicals. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d : ℕ} {X A : Type} [AddCommGroup X] [Fintype X] [AddCommGroup A] [Fintype A]
  {f : (Fin d → X) → A}

def marginal (hf : Multi f) : AddSubgroup X := ⨅ i, BiasRigidity.kernel hf i

lemma mem_marginal (hf : Multi f) {x : X} :
    x ∈ marginal hf ↔ ∀ i y, f (BiasRigidity.atSlot i y x) = 0 := by
  simp only [marginal,AddSubgroup.mem_iInf,BiasRigidity.mem_kernel]

theorem common_rigidity (d : ℕ) [NeZero d] {a : ℝ} (ha : 0 < a) :
    ∃ B : ℕ, ∀ (X A : Type) [AddCommGroup X] [Fintype X] [AddCommGroup A] [Fintype A]
      (f : (Fin d → X) → A) (hf : Multi f),
      (𝔼 x, if f x = 0 then (1:ℝ) else 0) = a →
        Nat.card (AddSubgroup.closure (range f)) ≤ B ∧ (marginal hf).index ≤ B^d := by
  obtain ⟨B,hB⟩ := BiasRigidity.vector_rigidity (κ:=Fin d) ha
  refine ⟨B,?_⟩
  intro X A _ _ _ _ f hf he
  obtain ⟨h,h'⟩ := hB (fun _ => X) A f hf he
  refine ⟨h,(AddSubgroup.index_iInf_le _).trans ?_⟩
  have hin := Finset.prod_le_prod' (s:=Finset.univ)
    (f:=fun i => (BiasRigidity.kernel hf i).index) (g:=fun _ => B) (fun i _ => h' i)
  simpa using hin

end WordSpectrum

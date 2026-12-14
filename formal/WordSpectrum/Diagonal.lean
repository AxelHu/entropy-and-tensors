import WordSpectrum.Symbols

/-! Putting a multilinear map in disjoint slots makes a permutation sum into a Kronecker test. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p d : ℕ} {A X : Type} [AddCommGroup A] [AddCommGroup X]

def array (p : ℕ) (c : Symbol d) : Template p d (Fin d) :=
  fun j => ∑ σ : Equiv.Perm (Fin d), if j = (σ : Fin d → Fin d) then (c σ : ZMod p) else 0

def Primitive (c : Symbol d) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ σ, (c σ : ZMod p) ≠ 0

lemma array_nonzero {c : Symbol d} (hc : ∃ σ, (c σ : ZMod p) ≠ 0) : array p c ≠ 0 := by
  obtain ⟨σ,hσ⟩ := hc
  intro he
  have hj (τ : Equiv.Perm (Fin d)) : (σ : Fin d → Fin d) = τ ↔ σ = τ :=
    ⟨fun h => Equiv.ext fun i => congrFun h i,fun h => by rw [h]⟩
  exact hσ (by simpa [array,hj] using congrFun he σ)

def diagonal (f : (Fin d → X) → A) (x : Fin d → Fin d → X) := f (fun i => x i i)

lemma diagonal_multi {f : (Fin d → X) → A} (hf : Multi f) : Multi (diagonal f) := by
  intro i x y z
  have h (u : Fin d → Fin d → X) :
      (fun j => input i x u j j) = input i (fun j => x j j) (fun j => u j j) := by
    funext j; by_cases hj : i = j <;> simp [input,hj]
  have ha : (fun j => (y+z) j j) = (fun j => y j j) + (fun j => z j j) := rfl
  simp only [diagonal,h,ha,hf i _ _ _]

omit [AddCommGroup X] in
lemma test_symbol [Fintype X] [NeZero p] (c : Symbol d) (f : (Fin d → X) → ZMod p) :
    law (test (array p c) f) = law (applySymbol c (diagonal f)) := by
  apply law_equiv (Equiv.piComm (fun _ _ : Fin d => X))
  intro x
  simp only [test,array,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp [ite_mul,zsmul_eq_mul,diagonal]
  rfl

lemma generated_array {f : (Fin d → X) → ZMod p} [Fintype X] [NeZero p]
    (c : Symbol d) (hf : Multi f) : law (test (array p c) f) ∈ generated c (ZMod p) := by
  rw [test_symbol]
  exact generated_mem c (diagonal_multi hf)

end WordSpectrum

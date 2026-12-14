import WordSpectrum.Tower

/-! The scalar Kronecker spectrum attains the same rank for every nonzero coefficient array. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p d : ℕ} [NeZero p] {ι : Type} [Fintype ι]

def kronecker (c : Template p d ι) : Set ℝ :=
  {x | ∃ (W : Alphabet) (f : (Fin d → W.obj) → ZMod p), Multi f ∧ probe c f = x}

lemma kronecker_zero (c : Template p (d+2) ι) (hc : c ≠ 0) :
    (0:ℝ) ∈ stage (closure (kronecker c)) (ω^(d:Rank)) := by
  let a := fun _ : Unit => c
  have h := dense_arrays (d+1) a ⟨(),hc⟩ (fun _ => 1) (fun _ => one_pos)
  have hr : score (fun _ : Unit => 1) '' readings a ⊆ kronecker c := by
    rintro _ ⟨_,⟨W,f,hf,rfl⟩,rfl⟩
    exact ⟨W,f,hf,by simp [score,a]⟩
  have hm : score (fun _ : Unit => 1) (fun i => mask (a i)) = 0 := by
    simp [score,a,mask,hc]
  rw [hm,depth] at h
  exact stage_mono (closure_mono hr) _ h

end WordSpectrum

import WordSpectrum.Probe
import WordSpectrum.Ambient

/-! A single ambient upper bound for every nonzero tensor probe and the moment pool. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d p : ℕ} [NeZero p] {ι : Type} [Fintype ι]

def exactRank (d : ℕ) (C : Set ℝ) : Prop :=
  (∀ x ∈ closure C, ∃ r : ℚ, (r:ℝ) = x) ∧
  stage (closure C) (ω^(d:Rank)) = {0} ∧ C.WellFoundedOn (· > ·)

theorem ceiling {C : Set ℝ} (h : C ⊆ phases (Fin (d+2)))
    (hz : (0:ℝ) ∈ stage (closure C) (ω^(d:Rank))) : exactRank d C := by
  obtain ⟨hr,ht,hw⟩ := PrimitiveInverse.eberhard (d+2) (by omega)
  rw [Nat.add_sub_cancel] at ht
  refine ⟨fun x hx => hr x (closure_mono h hx),?_,hw.mono le_rfl h⟩
  exact Subset.antisymm (ht ▸ stage_mono (closure_mono h) _) (singleton_subset_iff.mpr hz)

lemma probe_in_phase (c : Template p d ι) {X : Type} [AddCommGroup X] [Fintype X]
    {f : (Fin d → X) → ZMod p} (hf : Multi f) : probe c f ∈ phases (Fin d) :=
  admissible_mod (p:=p) (f:=test c f) (test_multi hf c) (Equiv.refl _)

theorem tensor_rank (c : Template p (d+2) ι) (hc : c ≠ 0) :
    exactRank d (kronecker c) := by
  apply ceiling _ (kronecker_zero c hc)
  rintro _ ⟨W,f,hf,rfl⟩
  exact probe_in_phase c hf

end WordSpectrum

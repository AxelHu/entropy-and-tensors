import BiasSpectrum.Spectrum
import BiasSpectrum.Moments

/-! Eberhard's Problem 4.3 for honest multilinear phases.
The arity is k ≥ 2. The external input `FieldInverse` appears in the
theorem signatures, not as an axiom. See also `phases_lower`,
`laws_iff_center`, `stabilizer_formula`, `laws_last`, `laws_lower` and
`moment_last`. -/

namespace BiasSpectrum
open Set
open scoped Ordinal

theorem eberhard_problem_4_3 (k : ℕ) (hk : 2 ≤ k) (h : FieldInverse (Fin k)) :
    (∀ x ∈ closure (phases (Fin k)), ∃ r : ℚ, (r:ℝ) = x) ∧
    stage (closure (phases (Fin k))) (ω^((k-2:ℕ):Rank)) = {0} ∧
    (phases (Fin k)).WellFoundedOn (· > ·) := by
  haveI : NeZero k := ⟨by omega⟩
  obtain ⟨hr,hs,hw⟩ := bias_spectrum h (d:=k-2) (by rw [Fintype.card_fin];omega)
  exact ⟨hr,hs,hw.mono le_rfl subset_closure⟩

#print axioms eberhard_problem_4_3
end BiasSpectrum

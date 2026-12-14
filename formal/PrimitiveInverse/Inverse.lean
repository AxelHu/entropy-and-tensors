import PrimitiveInverse.Decay
import PrimitiveInverse.Rank

/-! The resulting qualitative inverse theorem over every prime field.
No partition-rank bound is imported as a hypothesis. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

theorem inverse (κ : Type) [Fintype κ] [DecidableEq κ] : FieldInverse κ := by
  intro p hp s hs ε hε
  change ∃ k, ∀ (m : κ → ℕ) (g : Data p m → ZMod p), Atom s g →
    ε ≤ bias ZMod.stdAddChar g → RankAt s g k
  by_contra! hex
  choose N T ht hb hr using hex
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hn : T ∉ low U p N s.val := by
    intro h
    obtain ⟨k,hk⟩ := bounded h
    obtain ⟨r,ha,hle⟩ := (hk.and ((eventually_ge_atTop k).filter_mono
      (Ultrafilter.of_le _))).exists
    exact hr r (RankAt.pad hs ha hle)
  have hd := vanishing s.property (f:=T) (fun r => ht r) hn
  obtain ⟨r,h⟩ := (hd.eventually_lt_const hε).exists
  exact h.not_ge (hb r)

#print axioms inverse

end
end PrimitiveInverse

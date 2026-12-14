import WordSpectrum.Families
import WordSpectrum.Observe

/-! The final law and all final moments in any nonempty absorbing family. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d m : ℕ} {c : Symbol (d+2)} {A : Type} [AddCommGroup A] [Fintype A]
  {S : Set (Law A)}

lemma Family.independent_mem (hs : Family c S) (hc : Primitive c) (hne : S.Nonempty) :
    independent ∈ closure S := by
  obtain ⟨μ,hμ⟩ := hne
  have hm : MapsTo (fun ν => μ*ν) (generated c A) (closure S) := hs.absorb μ hμ
  have ht := hm.closure (continuous_const.mul continuous_id) (uniform_limit hc)
  rw [closure_closure] at ht
  have e : μ*independent = independent := by
    obtain ⟨X,f,_,e⟩ := hs.actual hμ
    rw [←e]
    funext χ
    by_cases h : χ = 0 <;> simp [independent_apply,h,law_zero]
  exact e ▸ ht

theorem Family.last (hs : Family c S) (hc : Primitive c) (hne : S.Nonempty) :
    stage (closure S) (ω^(d:Rank)*primeLength (Nat.card A)) = {independent} := by
  apply Subset.antisymm
  · rw [←PrimitiveInverse.last_law (κ:=Fin (d+2)) (Fintype.card_fin _)]
    exact stage_mono (closure_mono hs.actual) _
  · rw [hs.stable hc,singleton_subset_iff]
    exact ⟨hs.independent_mem hc hne,by rw [full_stabilizer];simp⟩

theorem Family.last_moment (hs : Family c S) (hc : Primitive c) (hne : S.Nonempty)
    (hm : 0 < m) :
    stage (closure (moment m '' S)) (ω^(d:Rank)*primeLength (Nat.card A)) =
      {(Fintype.card A:ℝ)⁻¹} := by
  rw [observe_subset hs.actual (moment_strict hm),hs.last hc hne,
    image_singleton,moment_independent hm]

end WordSpectrum

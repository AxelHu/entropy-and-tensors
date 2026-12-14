import PrimitiveInverse.Slicing

/-! Induction on the support. No sequence with uniformly positive
bias can lie outside the span of proper products and eventually zero
sequences. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

variable [Fintype κ] [Fact p.Prime]

theorem vanishing (hs : s.Nonempty) {f : Word p n} (hf : f ∈ forms p n s)
    (hn : f ∉ low u p n s) :
    Tendsto (fun r => bias ZMod.stdAddChar (f r)) u (𝓝 0) := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases h : s.card = 1
    · have hz : ∀ᶠ r in u, f r ≠ 0 :=
        Ultrafilter.eventually_not.mpr (fun hz => hn (low_null hf hz))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz] with r hr
      have hm : Atom (⟨s,hs⟩ : Slot κ) (f r) := forms_at hf r
      let a := packHom (f r) (hm.singleton h)
      have hp : ZMod.stdAddChar.compAddMonoidHom a ≠ 0 := by
        intro he
        apply hr
        funext x
        apply ZMod.injective_stdAddChar
        rw [Pi.zero_apply,AddChar.map_zero_eq_one]
        exact DFunLike.congr_fun he x
      have he : mean ZMod.stdAddChar (f r) = 0 := AddChar.expect_eq_zero_iff_ne_zero.mpr hp
      simp [bias,he]
    obtain ⟨i,hi⟩ := hs
    have ht : (s.erase i).Nonempty := by
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i,hi⟩
      rw [← Finset.card_pos,Finset.card_erase_of_mem hi];omega
    have d : Frame.Decay u p n (s.erase i) := by
      intro a ha ha' g hg hn'
      have hsub : a ⊂ s := ⟨ha.trans (Finset.erase_subset _ _),
        fun h' => Finset.notMem_erase i s (ha (h' hi))⟩
      exact ih a hsub ha' hg hn'
    apply Frame.enlarge d ht (Finset.notMem_erase i s)
    · rwa [Finset.insert_erase hi]
    · rwa [Finset.insert_erase hi]

#print axioms vanishing

end
end PrimitiveInverse

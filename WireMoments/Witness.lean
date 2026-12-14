import FourCopies.Spectrum

/-! A single frequency witnesses failure of inclusion of represented
values modulo traces. The target here can be the raw Gram register. -/
namespace WireMoments
open FourCopies

variable {G X Y : Type*} [AddCommGroup G] [Finite G]

theorem separate (L : AddSubgroup G) (a : G) (h : a ∉ L) :
    ∃ χ : AddChar G ℂ, (∀ y ∈ L, χ y=1) ∧ χ a≠1 := by
  let π := QuotientAddGroup.mk' L
  have e : π a≠0 := (QuotientAddGroup.eq_zero_iff a).not.mpr h
  have u : ∃ ψ : AddChar (G ⧸ L) ℂ, ψ (π a)≠1 := by
    by_contra! no
    have m : ∀ ψ, freq (fun _ : Unit => π a) ψ =
        freq (fun _ : Unit => (0 : G ⧸ L)) ψ := by
      intro ψ
      simp [freq,no]
    obtain ⟨_,z⟩ := detect m ()
    exact e z.symm
  obtain ⟨ψ,hψ⟩ := u
  refine ⟨ψ.compAddMonoidHom π,?_,hψ⟩
  intro y hy
  change ψ (π y) = 1
  have t : π y=0 := (QuotientAddGroup.eq_zero_iff y).mpr hy
  rw [t,AddChar.map_zero_eq_one]

theorem witness [Fintype X] [Fintype Y] [AddCommGroup X] (q : X → G) (r : Y → G)
    (L : AddSubgroup G) (inL : ∀ y, r y∈L) (z : X) (notL : q z ∉ L)
    (polar : ∀ x, diff q z x ∈ L) :
    ∃ χ, freq q χ = 0 ∧ freq r χ = (Fintype.card Y : ℂ) := by
  obtain ⟨χ,trivial,nontriv⟩ := separate L (q z) notL
  refine ⟨χ,?_,?_⟩
  · by_contra h
    exact nontriv ((silent_of_nonzero h) z (fun x => trivial _ (polar x)))
  · simp [freq,fun y => trivial _ (inL y)]

end WireMoments

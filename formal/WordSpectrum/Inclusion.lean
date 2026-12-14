import WordSpectrum.Uniform

/-! Extension of characters and the Haar idempotent supported on a stabilizer. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma all_of_no_annihilator [Finite A] (H : AddSubgroup A)
    (h : ∀ χ : AddChar A ℂ, H ≤ charKernel χ → χ = 0) : H = ⊤ := by
  apply top_unique
  intro x _
  rw [← QuotientAddGroup.eq_zero_iff]
  by_contra hx
  obtain ⟨χ,hχ⟩ := AddChar.exists_apply_ne_zero.mpr hx
  let π := QuotientAddGroup.mk' H
  have he : χ.compAddMonoidHom π = 0 := by
    apply h
    intro a ha
    have hz : π a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ha
    exact (congrArg χ hz).trans χ.map_zero_eq_one
  exact hχ (DFunLike.congr_fun he x)

lemma extend_char [Fintype A] [Fintype B] {π : A →+ B} (hπ : Function.Injective π)
    (χ : AddChar A ℂ) : ∃ ψ : AddChar B ℂ, ψ.compAddMonoidHom π = χ := by
  let f : AddChar B ℂ →+ AddChar A ℂ :=
    { toFun := fun ψ => ψ.compAddMonoidHom π
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hs : f.range = ⊤ := by
    apply all_of_no_annihilator
    intro ξ h
    obtain ⟨x,rfl⟩ := AddChar.doubleDualEmb_bijective.2 ξ
    rw [AddChar.doubleDualEmb_eq_zero]
    apply hπ
    rw [map_zero]
    by_contra hx
    obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr hx
    exact hψ (h (show f ψ ∈ f.range from ⟨ψ,rfl⟩))
  change χ ∈ f.range
  rw [hs];exact AddSubgroup.mem_top _

lemma push_injective [Fintype A] [Fintype B] {π : A →+ B} (hπ : Function.Injective π) :
    Function.Injective (forward π) := by
  intro μ ν e
  funext χ
  obtain ⟨ψ,rfl⟩ := extend_char hπ χ
  exact congrFun e ψ

lemma invariant [Fintype A] {μ : Law A} (H : AddSubgroup A) (h : H ≤ stabilizer μ) :
    μ * forward H.subtype independent = μ := by
  funext χ
  by_cases he : μ χ = 0
  · simp [he]
  have hχ : χ.compAddMonoidHom H.subtype = 0 := by
    ext x
    exact h x.property χ he
  simp [forward,independent_apply,hχ]

end WordSpectrum

import PolynomialSpectrum.Last

/-! Sharp terminal stages for primitive complex means and their absolute values. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {A : Type} [AddCommGroup A] [Fintype A] [Nontrivial A] {χ : AddChar A ℂ}

theorem trace_last {T : Type} [TopologicalSpace T] [T2Space T]
    (hχ : Function.Injective χ) (d : ℕ)
    {f : ℂ → T} (hf : Continuous f) {g : ℝ → T} (hg : Continuous g)
    (hi : Function.Injective g) (he : ∀ x : ℝ, 0 ≤ x → f x = g x) :
    stage ((fun μ => f (μ χ)) '' cloud (d+2) A) (ω^(d:Rank)) = {f 0} := by
  have hc : Continuous (fun μ : Law A => f (μ χ)) := hf.comp (continuous_apply _)
  refine Subset.antisymm ((compact_stage_image (cloud_compact _ _) hc _).trans ?_) ?_
  · rintro _ ⟨μ,hμ,rfl⟩
    exact congrArg f (faithful_vanish hχ hμ)
  · obtain ⟨K,_,hp⟩ := prime_inside (⊤ : AddSubgroup A) (by
      have hA : 1 < Fintype.card A := Fintype.one_lt_card
      simpa [Nat.card_eq_fintype_card] using hA.ne')
    obtain ⟨θ,hθ,_⟩ := prime_embed hp
    let p := Nat.card K
    haveI : Fact p.Prime := ⟨hp⟩
    have hz : χ.compAddMonoidHom θ ≠ 0 := by
      intro h
      have ht : χ (θ 1) = 1 := DFunLike.congr_fun h 1
      exact one_ne_zero (hθ (hχ (ht.trans (by rw [map_zero,AddChar.map_zero_eq_one]))))
    have hs : g '' Prime.slice p d ⊆ (fun μ => f (μ χ)) '' cloud (d+2) A := by
      rintro _ ⟨x,hx,rfl⟩
      change Prime.line p x ∈ laws (Fin (d+2)) (ZMod p) at hx
      have hm := include_laws (laws_forward θ hx)
      rw [Fintype.card_fin] at hm
      refine ⟨_,hm,?_⟩
      have hr := laws_real (PrimitiveInverse.inverse _) (by simp) hx (χ.compAddMonoidHom θ)
      simp only [Prime.line,if_neg hz,Complex.norm_real,Complex.ofReal_inj] at hr
      have hpos : 0 ≤ x := hr.symm ▸ norm_nonneg _
      simpa only [forward,Prime.line,if_neg hz] using he x hpos
    have h := stage_mono hs _ (stage_image hg hi _ (mem_image_of_mem g (Prime.slice_last p d)))
    rw [←he 0 le_rfl,Complex.ofReal_zero] at h
    exact singleton_subset_iff.mpr h

theorem means_last (hχ : Function.Injective χ) (d : ℕ) :
    stage ((fun μ => μ χ) '' cloud (d+2) A) (ω^(d:Rank)) = {0} :=
  trace_last hχ d (f:=id) continuous_id Complex.continuous_ofReal
    Complex.ofReal_injective (fun _ _ => rfl)

theorem moduli_last (hχ : Function.Injective χ) (d : ℕ) :
    stage (coeff χ '' cloud (d+2) A) (ω^(d:Rank)) = {0} := by
  have h := trace_last hχ d (f:=fun z => ‖z‖) continuous_norm (g:=id) continuous_id
    Function.injective_id (fun x hx => by simp [Real.norm_of_nonneg hx])
  simpa only [coeff,norm_zero] using h

#print axioms means_last
#print axioms moduli_last

end PolynomialSpectrum

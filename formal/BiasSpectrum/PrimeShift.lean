import BiasSpectrum.Slice
import BiasSpectrum.Positive

/-! A prime-order kernel lifts one full block of derivatives. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

variable [Fintype A] {B : Type} [AddCommGroup B] {π : A →+ B} {p : ℕ}
  {d : ℕ}

omit [Fintype A] in
lemma prime_embed {K : AddSubgroup A} (hp : (Nat.card K).Prime) :
    ∃ θ : ZMod (Nat.card K) →+ A, Function.Injective θ ∧ θ.range = K := by
  haveI : IsSimpleAddGroup K := (AddCommGroup.is_simple_iff_prime_card).mpr hp
  let e : ZMod (Nat.card K) ≃+ K := zmodAddCyclicAddEquiv IsSimpleAddGroup.isAddCyclic
  let θ := K.subtype.comp e.toAddMonoidHom
  refine ⟨θ,Subtype.val_injective.comp e.injective,?_⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩;exact (e x).property
  · intro y hy
    obtain ⟨x,he⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x,congrArg Subtype.val he⟩

variable [Fact p.Prime] {θ : ZMod p →+ A}

lemma prime_path_injective (hi : Function.Injective θ) :
    Function.Injective (fun r => forward θ (Prime.line p r)) := by
  have hn : θ 1 ≠ 0 := by rw [←map_zero θ];exact hi.ne one_ne_zero
  obtain ⟨χ,hχ⟩ := AddChar.exists_apply_ne_zero.mpr hn
  have he : χ.compAddMonoidHom θ ≠ 0 := fun e => hχ (DFunLike.congr_fun e 1)
  intro x y h
  simpa only [forward,Prime.line,if_neg he,Complex.ofReal_inj] using congrFun h χ

omit [Fintype A] in
lemma prime_path_last (hπ : Function.Surjective π) (hr : θ.range = π.ker) (μ : Law A) :
    μ * forward θ (Prime.line p 0) = liftLaw π (forward π μ) := by
  funext χ
  have he : χ.compAddMonoidHom θ = 0 ↔ π.ker ≤ charKernel χ := by
    rw [←hr]
    constructor
    · rintro e _ ⟨x,rfl⟩;exact DFunLike.congr_fun e x
    · intro h;ext x;exact h (show θ x ∈ θ.range from ⟨x,rfl⟩)
  rw [liftLaw_project hπ]
  by_cases h : π.ker ≤ charKernel χ <;> simp [forward,Prime.line,he,h]

lemma prime_shift_genuine [Nonempty κ] (hk : Fintype.card κ = d+2)
    (hπ : Function.Surjective π) (hi : Function.Injective θ) (hr : θ.range = π.ker) :
    MapsTo (liftLaw π) (genuine κ B) (stage (laws κ A) (ω^(d:Rank))) := by
  intro ν hν
  obtain ⟨μ,hμ,rfl⟩ := genuine_lift hπ hν
  let f := fun r => μ * forward θ (Prime.line p r)
  have hc : Continuous f := continuous_const.mul
    ((continuous_forward θ).comp (Prime.line_continuous p))
  have hf : Function.Injective f := (genuine_cancel (by omega : 2 ≤ Fintype.card κ) hμ).comp
    (prime_path_injective hi)
  have hs : f '' Prime.slice p d ⊆ laws κ A := by
    rintro _ ⟨r,hr,rfl⟩
    have h : Prime.line p r ∈ laws κ (ZMod p) := by
      rw [laws_reindex (Fintype.equivFinOfCardEq hk).symm]
      exact hr
    exact laws_mul (subset_closure hμ) (laws_forward θ h)
  rw [←prime_path_last hπ hr]
  exact stage_mono hs _ (stage_image hc hf _ (mem_image_of_mem f (Prime.slice_last p d)))

theorem prime_shift [Nonempty κ] (hk : Fintype.card κ = d+2)
    (hπ : Function.Surjective π) (hp : (Nat.card π.ker).Prime) :
    MapsTo (liftLaw π) (laws κ B) (stage (laws κ A) (ω^(d:Rank))) := by
  haveI : Fact (Nat.card π.ker).Prime := ⟨hp⟩
  obtain ⟨θ,hi,hr⟩ := prime_embed hp
  have h := (prime_shift_genuine hk hπ hi hr).closure (liftLaw_continuous π)
  rw [(stage_closed (show IsClosed (laws κ A) from isClosed_closure) _).closure_eq] at h
  exact h

#print axioms prime_shift

end
end BiasSpectrum

import WordSpectrum.Inclusion

/-! All convolution-stable subfamilies have exactly the same pointwise thresholds. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d m : ℕ} {c : Symbol (d+2)} {A : Type} [AddCommGroup A] [Fintype A]

structure Family (c : Symbol (d+2)) (S : Set (Law A)) : Prop where
  actual : S ⊆ genuine (Fin (d+2)) A
  absorb : ∀ μ ∈ S, ∀ ν ∈ generated c A, μ*ν ∈ closure S

variable {S : Set (Law A)}

lemma Family.lower (hs : Family c S) (hc : Primitive c) (H : AddSubgroup A)
    {μ : Law A} (hμ : μ ∈ closure S) (hh : H ≤ stabilizer μ) :
    μ ∈ stage (closure S) (ω^(d:Rank)*primeLength (Nat.card H)) := by
  let α : Rank := ω^(d:Rank)*primeLength (Nat.card H)
  have ht : independent ∈ stage (output c H) α := by
    unfold α
    rw [final_law hc]
    exact mem_singleton _
  let f := fun ν => ν * forward H.subtype independent
  have hm : MapsTo f S (stage (closure S) α) := by
    intro ν hν
    let g := fun ρ => ν * forward H.subtype ρ
    have hg : Continuous g := continuous_const.mul (continuous_forward H.subtype)
    have hi : Function.Injective g :=
      (genuine_cancel (by simp) (hs.actual hν)).comp (push_injective (π:=H.subtype) Subtype.val_injective)
    have ha : MapsTo g (generated c H) (closure S) := fun _ h =>
      hs.absorb ν hν _ (generated_forward c H.subtype h)
    have hb := ha.closure hg
    rw [closure_closure] at hb
    exact stage_mono hb.image_subset _ (stage_image hg hi _ (mem_image_of_mem g ht))
  have h := hm.closure (continuous_id.mul continuous_const) hμ
  rw [(stage_closed isClosed_closure _).closure_eq] at h
  simpa only [f,invariant H hh] using h

theorem Family.stable (hs : Family c S) (hc : Primitive c) (j : ℕ) :
    stage (closure S) (ω^(d:Rank)*j) =
      {μ ∈ closure S | j ≤ primeLength (Nat.card (stabilizer μ))} := by
  ext μ
  constructor
  · intro h
    have hu := stage_mono (closure_mono hs.actual) _ h
    change μ ∈ stage (laws (Fin (d+2)) A) _ at hu
    rw [PrimitiveInverse.stabilizers (Fintype.card_fin _) j] at hu
    exact ⟨stage_subset _ _ h,hu.2⟩
  · rintro ⟨h,hj⟩
    exact stage_anti (mul_le_mul_right (Nat.cast_le.mpr hj) _)
      (hs.lower hc (stabilizer μ) h le_rfl)

end WordSpectrum

import ExteriorSieve.Conditioning

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K W] [Finite K] [Finite W]

lemma aut_size : Nat.card K ^ (finrank K W * finrank K W) ≤
    Nat.card (W ≃ₗ[K] W) * Nat.card K ^ (finrank K W) := by
  letI := Fintype.ofFinite W
  letI := Fintype.ofFinite K
  haveI : Finite (W →ₗ[K] W) := Module.finite_of_finite K
  haveI : Finite (W ≃ₗ[K] W) := Finite.of_injective
    (fun f : W ≃ₗ[K] W => (f : W → W)) DFunLike.coe_injective
  let bad (f : W →ₗ[K] W) := ¬Injective f
  let C : {v : W // v ≠ 0} → (W →ₗ[K] W) → Prop :=
    fun v f => (K ∙ v.val) ≤ f.ker
  have cov (f : W →ₗ[K] W) (h : bad f) : ∃ v, C v f := by
    by_contra hn
    apply h
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hz
    exact hn ⟨⟨v,hz⟩,(Submodule.span_singleton_le_iff_mem v _).mpr hv⟩
  have bnd (v) :
      Nat.card {f // C v f} * Nat.card K ^ finrank K W ≤ Nat.card (W →ₗ[K] W) := by
    have e := incidence (W := W) (K ∙ v.val)
    rw [finrank_span_singleton v.property,one_mul] at e
    exact e.le
  have h := scaled_union bad C (pow_pos Nat.card_pos _) cov bnd
  have m : Nat.card {v : W // v ≠ 0} + 1 = Nat.card W := by
    simp only [Nat.card_eq_fintype_card]
    have z := Fintype.card_subtype_compl (fun v : W => v = 0)
    rw [Fintype.card_subtype_eq] at z
    rw [z,Nat.sub_add_cancel Fintype.card_pos]
  have all : Nat.card (W →ₗ[K] W) ≤ Nat.card (W ≃ₗ[K] W) + Nat.card {f // bad f} := by
    let dec : (W ≃ₗ[K] W) ⊕ {f // bad f} → (W →ₗ[K] W) :=
      Sum.elim (fun e => e.toLinearMap) Subtype.val
    have sur : Surjective dec := by
      intro f
      by_cases p : Injective f
      · exact ⟨.inl (LinearEquiv.ofBijective f ⟨p,Finite.injective_iff_surjective.mp p⟩),rfl⟩
      exact ⟨.inr ⟨f,p⟩,rfl⟩
    rw [←Nat.card_sum]
    exact Nat.card_le_card_of_surjective dec sur
  rw [Module.natCard_eq_pow_finrank (K := K) (V := W)] at m
  have e := Nat.mul_le_mul_right (Nat.card K ^ finrank K W) all
  rw [add_mul] at e
  conv_lhs at e => rw [←m,mul_add,mul_one,mul_comm (Nat.card (W →ₗ[K] W))]
  rw [←count_maps (K := K) (V := W) (W := W)]
  omega

end ExteriorSieve
end

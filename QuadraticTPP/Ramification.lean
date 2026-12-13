import QuadraticTPP.Obstruction
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Lifting a primitive root and conjugation for a p-primary conductor. -/
noncomputable section
namespace QuadraticTPP
open NumberField IsCyclotomicExtension

lemma ramified {p s : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(s+1)} ℚ K] :
    ∃ (ζ : 𝓞 K) (σ : 𝓞 K ≃+* 𝓞 K) (φ : 𝓞 K →+* ℂ),
      Function.Injective φ ∧ IsPrimitiveRoot ζ (p^(s+1)) ∧
      φ (σ ζ) = (φ ζ)⁻¹ ∧ Prime (ζ-1) ∧ Associated (ζ-1) (σ (ζ-1)) ∧
      (ζ-1) ∣ (p : 𝓞 K) ∧ Associated (↑(p^s : ℕ) : 𝓞 K) ((ζ-1)^(Module.finrank ℚ K * s)) := by
  let z := zeta (p^(s+1)) ℚ K
  have hz : IsPrimitiveRoot z (p^(s+1)) := zeta_spec _ _ _
  let pol := Polynomial.cyclotomic.irreducible_rat (NeZero.pos (p^(s+1)))
  let τ := fromZetaAut hz.inv pol
  let σ := RingOfIntegers.mapAlgEquiv (k := ℚ) τ
  let ψ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let φ := ψ.toRingHom.comp (algebraMap (𝓞 K) K)
  have hv : Function.Injective φ := ψ.injective.comp (fun _ _ h => RingOfIntegers.ext h)
  refine ⟨hz.toInteger, σ.toRingEquiv, φ, hv, hz.toInteger_isPrimitiveRoot, ?_,
    hz.zeta_sub_one_prime, hz.toInteger_isPrimitiveRoot.associated_sub_one_map_sub_one σ, ?_, ?_⟩
  · change ψ (τ z) = (ψ z)⁻¹
    have hh : τ z = z⁻¹ := fromZetaAut_spec hz.inv pol
    rw [hh, map_inv₀]
  · exact Ideal.mem_span_singleton.mp (Rat.p_mem_span_zeta_sub_one p s hz)
  · have h := Rat.map_eq_span_zeta_sub_one_pow p s hz
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_pow] at h
    rw [Nat.cast_pow, pow_mul]
    exact (Ideal.span_singleton_eq_span_singleton.mp h).pow_pow

end QuadraticTPP

import WordSpectrum.Translate
import PrimitiveInverse

/-! Integral permutation images have the very same stabilizer thresholds as all laws. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d : ℕ} {c : Symbol (d+2)} {A : Type} [AddCommGroup A] [Fintype A]

lemma lower (hc : Primitive c) {μ : Law A} (hμ : μ ∈ output c A)
    {j : ℕ} (hj : j ≤ primeLength (Nat.card (stabilizer μ))) :
    μ ∈ stage (output c A) (ω^(d:Rank)*j) := by
  induction j generalizing A with
  | zero => simpa using hμ
  | succ j ih =>
    obtain ⟨K,hK,hp⟩ := prime_inside (stabilizer μ) (by
      intro e;rw [e,primeLength_one] at hj;omega)
    let π := QuotientAddGroup.mk' K
    have hπ := QuotientAddGroup.mk'_surjective K
    have hn : π.ker ≤ stabilizer μ := (QuotientAddGroup.ker_mk' K).le.trans hK
    have hp' : (Nat.card π.ker).Prime := by rw [show π.ker = K from QuotientAddGroup.ker_mk' K];exact hp
    letI := Fintype.ofFinite (A ⧸ K)
    have hl := quotient_length μ hn hp'
    have hh := ih (output_forward c π hμ) (by omega)
    have h' := stage_shift (liftLaw_continuous π) (liftLaw_injective hπ)
      (translate hc hπ hp') _ hh
    rw [liftLaw_stable hπ hn] at h'
    rw [show j+1=1+j from Nat.add_comm _ _,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact h'

theorem stable (hc : Primitive c) (j : ℕ) :
    stage (output c A) (ω^(d:Rank)*j) =
      {μ ∈ output c A | j ≤ primeLength (Nat.card (stabilizer μ))} := by
  ext μ
  constructor
  · intro hμ
    have h := stage_mono (output_sub c) _ hμ
    rw [PrimitiveInverse.stabilizers (Fintype.card_fin _) j] at h
    exact ⟨stage_subset _ _ hμ,h.2⟩
  · rintro ⟨hμ,hj⟩
    exact lower hc hμ hj

end WordSpectrum

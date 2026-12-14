import WordSpectrum.Lift
import WordSpectrum.PrimeSpace
import WordSpectrum.Probe
import WordSpectrum.ArrayAll
import BiasSpectrum.PrimeShift

/-! A prime-order kernel gives one complete block, without leaving the symbol image. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p d : ℕ} {c : Symbol (d+2)} {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma line_mem [Fact p.Prime] {k : ℕ} (hk : 0 < k) (c : Symbol k) :
    MapsTo (Prime.line p) (closure (kronecker (array p c))) (output c (ZMod p)) :=
  line_from_tests hk _ (generated c (ZMod p)) fun _ _ hf =>
    generated_array_all hf c _

variable [Fintype A] {π : A →+ B}

lemma translate_actual [Fact p.Prime] {θ : ZMod p →+ A}
    (hc : Primitive c) (hπ : Function.Surjective π)
    (hi : Function.Injective θ) (hr : θ.range = π.ker) :
    MapsTo (liftLaw π) (generated c B) (stage (output c A) (ω^(d:Rank))) := by
  intro ν hν
  obtain ⟨μ,hμ,rfl⟩ := generated_lift c π hπ hν
  let f := fun r => μ * forward θ (Prime.line p r)
  have hf : Continuous f := continuous_const.mul
    ((continuous_forward θ).comp (Prime.line_continuous p))
  have hinj : Function.Injective f :=
    (genuine_cancel (by simp) (generated_sub c hμ)).comp (prime_path_injective hi)
  have hs : f '' closure (kronecker (array p c)) ⊆ output c A := by
    rintro _ ⟨x,hx,rfl⟩
    exact output_mul (subset_closure hμ) (output_forward c θ (line_mem (Nat.succ_pos _) c hx))
  rw [←prime_path_last hπ hr]
  exact stage_mono hs _ (stage_image hf hinj _ (mem_image_of_mem f
    (kronecker_zero _ (array_nonzero (hc _ Fact.out)))))

theorem translate (hc : Primitive c) (hπ : Function.Surjective π)
    (hp : (Nat.card π.ker).Prime) :
    MapsTo (liftLaw π) (output c B) (stage (output c A) (ω^(d:Rank))) := by
  haveI : Fact (Nat.card π.ker).Prime := ⟨hp⟩
  obtain ⟨θ,hi,hr⟩ := prime_embed hp
  have h := (translate_actual hc hπ hi hr).closure (liftLaw_continuous π)
  rw [(stage_closed (show IsClosed (output c A) from isClosed_closure) _).closure_eq] at h
  exact h

end WordSpectrum

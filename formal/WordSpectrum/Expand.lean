import WordSpectrum.Sensor

/-! Multiplication and integer powers of observed word values correspond to addition of symbols. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {G A X : Type} [Group G] [AddCommGroup A] {n : ℕ}

lemma rotate_action (σ : Equiv.Perm (Fin n)) (c : Symbol n)
    (f : (Fin n → X) → A) (x : Fin n → X) :
    applySymbol (rotate σ c) f x = applySymbol c f (x ∘ σ) := by
  symm
  unfold applySymbol
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro τ
  change c τ • _ = rotate σ c (σ*τ) • _
  rw [rotate,inv_mul_cancel_left]
  rfl

lemma combine_action (z : ℤ) (a b : Symbol n) (f : (Fin n → X) → A) (x : Fin n → X) :
    applySymbol (z • a + b) f x = z • applySymbol a f x + applySymbol b f x := by
  simp only [applySymbol,Pi.add_apply,Pi.smul_apply,add_smul,Finset.sum_add_distrib,
    smul_assoc,Finset.smul_sum]

theorem Sensor.expand {φ : G → A} (hs : Sensor n φ) (r : Recipe n)
    (π : G → X) (f : (Fin (n+1) → X) → A)
    (he : ∀ x, φ (nest n x) = applySymbol (dynkin n) f (π ∘ x))
    (x : Fin (n+1) → G) : φ (word r x) = applySymbol (symbol r) f (π ∘ x) := by
  induction r with
  | nil => simp [word,symbol,applySymbol,hs.one]
  | cons p r ih =>
    rcases p with ⟨σ,z⟩
    rw [hs.cons,symbol,combine_action,rotate_action,ih,he]
    rfl

end WordSpectrum

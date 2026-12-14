import WordSpectrum.Observe
import WordSpectrum.Ambient
import BiasRigidity.Output

/-! One extra input handles arbitrary target groups, without choosing a basis or a field. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {d m : ℕ} {A : Type} [AddCommGroup A] [Fintype A]

def pool (c : Symbol d) (m : ℕ) : Set ℝ :=
  {x | ∃ A : Alphabet, x ∈ moment m '' generated c A.obj}

lemma fixed_sub (c : Symbol d) (m : ℕ) :
    moment m '' generated c A ⊆ pool c m := fun _ h => ⟨{obj:=A},h⟩

omit [Fintype A] in
lemma generated_pow {c : Symbol d} {μ : Law A} (h : μ ∈ generated c A) (hm : 0 < m) :
    μ^m ∈ generated c A := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    by_cases h₀ : m = 0
    · simpa [h₀] using h
    rw [pow_succ]
    exact generated_mul (ih (Nat.pos_of_ne_zero h₀)) h

lemma fold_moment (m : ℕ) (μ : Law A) :
    moment m μ = moment 1 (μ^m) := by
  simp [moment,norm_pow]

lemma zero_statistic {X : Fin (d+2) → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, Fintype (X i)] {f : (∀ i, X i) → A} (hf : ∀ i, LinearAt (input i) f) :
    moment 1 (law f) = 𝔼 x, if f x = 0 then (1:ℝ) else 0 := by
  rw [← BiasRigidity.dual_bias, BiasRigidity.dual_mean, ← moment_one hf,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact Finset.expect_nonneg (fun _ _ => by positivity)

lemma phase_embeds {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {X : κ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
    {f : (∀ i, X i) → ℂ} (hf : BiasRigidity.IsPhase f) (e : Fin d ≃ κ) :
    ‖𝔼 x, f x‖ ∈ phases (Fin d) := by
  obtain ⟨n,_,g,hg,h⟩ := BiasRigidity.encode hf
  have hb : bias ZMod.stdAddChar g = ‖𝔼 x, f x‖ := by
    simp only [bias,mean,h]
  rw [← hb]
  exact admissible_mod (p:=n) (f:=g) hg e

lemma zero_in_phases {μ : Law A} (h : μ ∈ genuine (Fin (d+2)) A) :
    moment 1 μ ∈ phases (Fin (d+3)) := by
  obtain ⟨X,f,hf,rfl⟩ := h
  rw [zero_statistic hf,← BiasRigidity.dual_bias]
  exact phase_embeds (BiasRigidity.dual_phase hf) (finSuccEquiv (d+2))

lemma pool_sub (c : Symbol (d+2)) (hm : 0 < m) :
    pool c m ⊆ phases (Fin (d+3)) := by
  rintro _ ⟨A,μ,hμ,rfl⟩
  rw [fold_moment]
  exact zero_in_phases (generated_sub c (generated_pow hμ hm))

end WordSpectrum

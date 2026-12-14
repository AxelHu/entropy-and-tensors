import SpectralFlags.Tower

/-! Flag realization with simultaneous character-degree and conductor statistics. -/
noncomputable section
namespace SpectralFlags
open Finset
open scoped Classical
variable {C : Type*} [AddCommGroup C] [Fintype C] {p n : ℕ} [NeZero p]

/-- A complete flag; index increases up to n, and then the flag is constant. -/
structure Chain (C : Type*) [AddCommGroup C] [Fintype C] (p n : ℕ) where
  obj : ℕ → AddSubgroup C
  monotone : Monotone obj
  init : obj 0 = ⊥
  full : obj n = ⊤
  size : ∀ i ≤ n, Fintype.card (obj i) = p^i
  step : ∀ i < n, ∀ x ∈ obj (i+1), p • x ∈ obj i

variable (V W : Chain C p n) (a : ℕ → ℤ)

def Chain.ann (V : Chain C p n) : ∀ c : C, p^n • c = 0 := by
  intro c
  have e := down V.obj V.monotone V.step (le_refl n)
    (show c ∈ V.obj n by rw [V.full];exact AddSubgroup.mem_top _) n
  rwa [Nat.sub_self,V.init,AddSubgroup.mem_bot] at e

abbrev Chain.map (V : Chain C p n) := inject V.obj V.ann

theorem embedded : Function.Injective V.map := faithful V.obj V.ann V.init

def profile (V : Chain C p n) (a : ℕ → ℤ) (ψ : AddChar (Ambient C p n) ℂ) : ℤ :=
  ∑ c : C, count V.obj a p n c * level (ψ.compAddMonoidHom V.map) p n c

def spectrum (V : Chain C p n) (a : ℕ → ℤ) (j : ℕ) (Φ : ℤ → ℂ) : ℂ :=
  ∑ ψ : AddChar (Ambient C p n) ℂ,
    silent (powers (Ambient C p n) (p^j)) ψ * Φ (profile V a ψ)

/-- All full flags give identical cyclic-block spectra at every central order cutoff. -/
theorem flag_spectrum (hp : Nat.Prime p) (pos : ∀ i, 0 < a i)
    (sep : ∀ i < n, reserve p C * a (i+1) ≤ a i) (j : ℕ) (Φ : ℤ → ℂ) :
    spectrum V a j Φ = spectrum W a j Φ := by
  have e (U : Chain C p n) :
      spectrum U a j Φ = test U.obj a p n U.map (powers (Ambient C p n) (p^j)) Φ := by
    unfold spectrum profile test
    simp_rw [(realize U.obj a hp U.ann U.init U.full U.step pos sep).2]
  rw [e V,e W]
  exact joint V.monotone W.monotone
    (fun i hi => (V.size i hi).trans (W.size i hi).symm) (min_le_left _ _)
    (cut V.obj V.ann V.monotone V.full V.step j)
    (cut W.obj W.ann W.monotone W.full W.step j) Φ

end SpectralFlags

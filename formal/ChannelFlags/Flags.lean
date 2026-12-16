import ChannelFlags.Ranks

/-! Flags may pause, and intersections may initially be zero. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open Module
variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

structure Flag (K U : Type*) [Field K] [AddCommGroup U] [Module K U] where
  atN : ℕ → Submodule K U
  mono : Monotone atN
  fin (n : ℕ) : FiniteDimensional K (atN n)
  step (n : ℕ) : finrank K (atN (n+1)) ≤ finrank K (atN n) + 1

attribute [instance] Flag.fin

noncomputable def Flag.w (X : Flag K U) (n : ℕ) := finrank K (X.atN n)
noncomputable def Flag.cut (X : Flag K U) (f : U →ₗ[K] V) : Flag K U where
  atN n := X.atN n ⊓ LinearMap.ker f
  mono _ _ h := inf_le_inf_right _ (X.mono h)
  fin n := Submodule.finiteDimensional_of_le (show X.atN n ⊓ LinearMap.ker f ≤ X.atN n from inf_le_left)
  step n := by
    have e := Submodule.finrank_mono (Submodule.map_mono (f := f) (X.mono (show n ≤ n + 1 by omega)))
    have h := X.step n
    have h₀ := split_rank (X.atN n) f
    have h₁ := split_rank (X.atN (n+1)) f
    omega

theorem Flag.split (X : Flag K U) (f : U →ₗ[K] V) (n : ℕ) :
    finrank K ((X.atN n).map f) + (X.cut f).w n = X.w n := split_rank _ _

theorem Flag.map_step (X : Flag K U) (f : U →ₗ[K] V) (n : ℕ) :
    finrank K ((X.atN (n+1)).map f) ≤ finrank K ((X.atN n).map f) + 1 := by
  have e : (X.cut f).w n ≤ (X.cut f).w (n+1) :=
    Submodule.finrank_mono ((X.cut f).mono (Nat.le_succ n))
  have h : X.w (n+1) ≤ X.w n + 1 := X.step n
  have h₀ := X.split f n
  have h₁ := X.split f (n+1)
  omega

theorem Flag.smaller (X : Flag K U) (f : U →ₗ[K] V) {n : ℕ}
    {x : U} (hx : x ∈ X.atN n) (ne : f x ≠ 0) : (X.cut f).w n < X.w n := by
  have := one_map (X.atN n) f x hx ne
  have := X.split f n
  omega

theorem Flag.cut_zero (X : Flag K U) (f : U →ₗ[K] V) {n b : ℕ}
    (hb : (X.cut f).w b = 0) (e : n ≤ b) : finrank K ((X.atN n).map f) = X.w n := by
  have h : (X.cut f).w n ≤ (X.cut f).w b := Submodule.finrank_mono ((X.cut f).mono e)
  have := X.split f n
  omega

noncomputable def fullFlag (X : ℕ → Submodule K U) (mx : Monotone X)
    (e : ∀ n, finrank K (X n) = n) : Flag K U where
  atN := X
  mono := mx
  fin n := by
    haveI := Module.finite_of_finrank_pos (show 0 < finrank K (X (n+1)) by rw [e]; omega)
    exact Submodule.finiteDimensional_of_le (mx (Nat.le_succ n))
  step n := by rw [e,e]
end ChannelFlags

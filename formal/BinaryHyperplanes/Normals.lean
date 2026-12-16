import BinaryHyperplanes.Test

/-! Parametrizing all singular pencil members including zero. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module Function
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
variable {B : V →ₗ[K] V →ₗ[K] W} {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Parameter (B : V →ₗ[K] V →ₗ[K] W) where
  g : V → Dual K W
  zero : g 0 = 0
  nz : ∀ x, x ≠ 0 → g x ≠ 0
  fibre : ∀ x, x ≠ 0 → ∀ e, g x e = 0 ↔ ∃ y, B x y = e
  uniq : ∀ x, x ≠ 0 → ∀ c : Dual K W, (∀ t, c (B x t) = 0) → c = 0 ∨ c = g x

omit [FiniteDimensional K V] in
theorem parameters (h : Regular B) (dim : finrank K V + 1 = finrank K W) :
    Nonempty (Parameter B) := by
  classical
  have ex (x : V) : ∃ c : Dual K W, (x = 0 → c = 0) ∧ (x ≠ 0 →
      c ≠ 0 ∧ (∀ e, c e = 0 ↔ ∃ y, B x y = e) ∧
      ∀ d : Dual K W, (∀ t, d (B x t) = 0) → d = 0 ∨ d = c) := by
    by_cases nx : x = 0
    · exact ⟨0,fun _ => rfl,fun bad => (bad nx).elim⟩
    obtain ⟨c,p⟩ := normal_of_map (B x) (h x nx) dim
    exact ⟨c,fun e => (nx e).elim,fun _ => p⟩
  choose g hg using ex
  exact ⟨g,(hg 0).1 rfl,fun x e => ((hg x).2 e).1,
    fun x e => ((hg x).2 e).2.1,fun x e => ((hg x).2 e).2.2⟩

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem Parameter.inj (P : Parameter B) (low : Thin B) : Injective P.g := by
  intro x y h
  by_cases nx : x = 0
  · subst x
    by_contra e
    exact P.nz y (Ne.symm e) (h.symm.trans P.zero)
  by_cases ny : y = 0
  · subst y
    exact (P.nz x nx (h.trans P.zero)).elim
  refine low (P.g x) (P.nz x nx) x y nx ny ?_ ?_
  · exact fun t => (P.fibre x nx _).mpr ⟨t,rfl⟩
  · rw [h]
    exact fun t => (P.fibre y ny _).mpr ⟨t,rfl⟩

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem Parameter.cover (P : Parameter B) (s : ∀ x y, B x y = B y x) (b : Basis ι K V)
    (nt : ∃ x : V, x ≠ 0) (c : Dual K W) :
    (pencil (table B b) c).det = 0 ↔ ∃ x, P.g x = c := by
  rw [singular s b c]
  constructor
  · rintro ⟨x,nx,hx⟩
    rcases P.uniq _ nx c hx with h|h
    · exact ⟨0,P.zero.trans h.symm⟩
    · exact ⟨x,h.symm⟩
  · rintro ⟨x,rfl⟩
    by_cases e : x = 0
    · subst x
      obtain ⟨y,ny⟩ := nt
      exact ⟨y,ny,fun _ => by rw [P.zero];rfl⟩
    exact ⟨x,e,fun t => (P.fibre x e _).mpr ⟨t,rfl⟩⟩
end BinaryHyperplanes

import BilinearMoments.Tableau

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

variable (A : Submodule K (V →ₗ[K] X))
  (P Q : Submodule K X) [FiniteDimensional K V] [FiniteDimensional K X] [Nontrivial X]
variable [Fintype (Submodule K X)]

omit [Fintype (Submodule K X)] in
lemma terminal_bound (h : P ≠ ⊥) (j : ℕ) :
    (tableau A).line j P + j ≤ finrank K A := by
  have h₁ := Submodule.finrank_mono (slice_le A P)
  have h₂ := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)
  simp only [finrank_bot] at h₂
  have h₃ := Nat.mul_le_mul_left j (show 1 ≤ finrank K P by omega)
  simp only [Lines.line,tableau]
  omega

lemma terminal (h : finrank K A < j) :
    (schedule A j).level = 0 ∧ j-finrank K A ≤ (schedule A j).gap := by
  let T := schedule A j
  have ht := T.level_eq
  have hp : T.first = ⊥ := by
    by_contra hn
    have hx := terminal_bound A _ hn j
    omega
  have hq : T.next ≠ ⊥ := by
    intro he
    have := T.different
    rw [he,hp] at this
    exact this rfl
  have hg := T.gap_eq
  have hb : (tableau A).line j T.first = 0 := by simp [hp,Lines.line,tableau,slice_bot]
  have hx := terminal_bound A _ hq j
  change T.level = 0 ∧ _ ≤ T.gap
  omega

omit [Nontrivial X] [Fintype (Submodule K X)] in
lemma full_card [Fintype K] [Fintype (Submodule K X)] :
    Fintype.card (Submodule K X) ≤ Fintype.card K ^ ((finrank K X)^2) := by
  haveI : Finite (X →ₗ[K] X) := Module.finite_of_finite K
  letI := Fintype.ofFinite (X →ₗ[K] X)
  have hs : Surjective (fun f : X →ₗ[K] X => LinearMap.range f) := by
    intro T
    obtain ⟨U,hU⟩ := T.exists_isCompl
    refine ⟨T.subtype.comp (T.linearProjOfIsCompl U hU),?_⟩
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact Subtype.property _
    intro x hx
    refine ⟨x,?_⟩
    change ((T.linearProjOfIsCompl U hU) (↑(⟨x,hx⟩ : T) : X) : X) = x
    rw [Submodule.linearProjOfIsCompl_apply_left]
  have hh := Fintype.card_le_of_surjective _ hs
  rwa [Module.card_eq_pow_finrank (K := K) (V := X →ₗ[K] X),finrank_linearMap,←sq] at hh


end BilinearMoments
end

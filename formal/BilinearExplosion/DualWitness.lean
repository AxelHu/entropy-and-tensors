import BilinearExplosion.ScalarFamily

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearMoments

variable [Finite K] [FiniteDimensional K V] [FiniteDimensional K X] [Fintype ι]
  {A : Submodule K (V →ₗ[K] X)} {B : Submodule K (VC K V X)}

variable {T : Type} [AddCommGroup T] [Module K T] [FiniteDimensional K T]

set_option maxHeartbeats 250000 in
/-- Nested row budgets give a single witness in any compatible
family with an injective linear parametrization. -/
theorem dual_witness (h : Compatible A B)
    (L : ι → Dual K X) (n : ι → ℕ) (N : ℕ)
    (ht : ∀ P : Submodule K X, P ≠ ⊥ →
      finrank K (slice A P) + ((finrank K X)^2 + 1) ≤ toll (cut L n N) P)
    (p : T →ₗ[K] VC K V X) (hp : Injective p) (hb : ∀ z, p z ∈ B) :
    ∃ z, 2 * finrank K T ≤ ∑ i, n i * min (n i) (rk (scalar (L i) (p z))) := by
  obtain ⟨f,hf⟩ := read_rows (N:=N) L n A ht
  let F := fun i => (scalar (L i)).comp p
  have hF : ∀ i u, ZeroDiag (F i u) := fun i u => scalar_zero h (hb u) (L i)
  have hi : ∀ x, (∀ i, pull (columnSpan (K := K) n f i).subtype (F i x) = 0) → x = 0 := by
    intro x hx
    apply hp
    rw [map_zero]
    exact column_detect h hf (hb x) hx
  exact read_pack n f F hF hi

end BilinearExplosion
end

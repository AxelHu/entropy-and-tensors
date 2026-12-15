import BilinearExplosion.ColumnDetect

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

variable {T : Type} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [FiniteDimensional K V] [Fintype ι]

lemma read_pack (n : ι → ℕ) (f : Fin N → V)
    (F : ι → T →ₗ[K] Bi K V)
    (hF : ∀ i u, ZeroDiag (F i u))
    (hi : ∀ x, (∀ i, pull (columnSpan (K := K) n f i).subtype (F i x) = 0) → x = 0) :
    ∃ z, 2 * finrank K T ≤ ∑ i, n i * min (n i) (rk (F i z)) := by
  let S := columnSpan (K := K) n f
  have hj : ∀ x ∈ (⊤ : Submodule K T),
      (∀ i ∈ univ, pull (S i).subtype (F i x) = 0) → x = 0 := by
    intro x _ hx
    exact hi _ (fun i => hx i (mem_univ _))
  obtain ⟨z,_,hz⟩ := compress_rank S F hF univ ⊤ hj
  rw [finrank_top] at hz
  refine ⟨z,hz.trans (sum_le_sum (fun i _ => ?_))⟩
  exact Nat.mul_le_mul (col_dim n i f) (min_le_min (col_dim n i f) le_rfl)

end BilinearExplosion
end

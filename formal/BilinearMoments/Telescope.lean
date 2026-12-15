import BilinearMoments.Contraction

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable {A : Submodule K (V →ₗ[K] X)} {B : Submodule K (V →ₗ[K] V →ₗ[K] X)}
  [FiniteDimensional K V] [FiniteDimensional K X]
  (h : Compatible A B) (f : Fin N → V)

include h

lemma row_charge (hj : j < N) :
    finrank K (pool B f j) ≤ finrank K (pool A f (j+1)) + finrank K (pool B f (j+1)) := by
  have he := FactorialThreshold.image_cost (ev (K:=K) (X:=X) (f ⟨j,hj⟩)) (pool B f j)
  rw [pool_next f hj] at he
  rw [←he]
  exact Nat.add_le_add_right (Submodule.finrank_mono (pool_maps h f hj)) _

lemma chain_charge (hj : j ≤ N) :
    finrank K B ≤ (∑ i ∈ Icc 1 j, finrank K (pool A f i)) + finrank K (pool B f j) := by
  induction j with
  | zero =>
    have he : pool B f 0 = B := le_antisymm (fun _ hh => hh.1)
      (fun _ hh => ⟨hh,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩)
    rw [he]
    simp
  | succ j ih =>
    rw [sum_Icc_succ_top (by omega),add_assoc]
    exact (ih (by omega)).trans (Nat.add_le_add_left (row_charge h f hj) _)

lemma contract :
    finrank K B ≤ (∑ i ∈ Icc 1 N, finrank K (pool A f i)) +
      finrank K B * finrank K (pool A f N) := by
  by_cases ht : finrank K (pool A f N) = 0
  · have he := pool_zero h f (Submodule.finrank_eq_zero.mp ht)
    have hh := chain_charge h f (le_refl N)
    rw [he,finrank_bot] at hh
    rwa [ht,mul_zero]
  have h₀ : finrank K B ≤ finrank K B * finrank K (pool A f N) := by
    simpa using Nat.mul_le_mul_left (finrank K B) (show 1 ≤ finrank K (pool A f N) by omega)
  omega


end BilinearMoments
end

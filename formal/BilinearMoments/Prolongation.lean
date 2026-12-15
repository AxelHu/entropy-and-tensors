import BilinearMoments.SurvivalMoment
import BilinearMoments.Telescope

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable {A : Submodule K (V →ₗ[K] X)} {B : Submodule K (V →ₗ[K] V →ₗ[K] X)}
  [FiniteDimensional K V] [FiniteDimensional K X]

def loss (l : ℕ) : ℕ := (l+1)^2*((l^2)^2+2)+1

lemma scheduled_bound [Fintype K] [Fintype V] [Nontrivial X] [Fintype (Submodule K X)]
    (h : Compatible A B) :
    finrank K B ≤ (∑ i ∈ Icc 1 (finrank K A), (schedule A i).level) + loss (finrank K X) := by
  let M := (finrank K X)^2
  let n := finrank K A + M + finrank K B + 1
  have hq : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α:=K)
  have hc : (Fintype.card (Submodule K X):ℝ) ≤ (Fintype.card K:ℝ)^M := by
    exact_mod_cast full_card (K:=K) (X:=X)
  have ht := terminal A (j:=n) (by unfold n;omega)
  have he := Lines.total_charge (b:=finrank K B) (schedule A) (Icc 1 n)
    (show n ∈ Icc 1 n from mem_Icc.mpr ⟨by unfold n;omega,le_refl _⟩) hq hc
    (fun i (f : Fin n → V) => finrank K (pool A f i))
    (fun _ hi => survival_moment _ (mem_Icc.mp hi).2)
    (fun f => contract h f) ht.1 (by unfold n at *;omega)
  have hs : (∑ i ∈ Icc 1 (finrank K A), (schedule A i).level) =
      ∑ i ∈ Icc 1 n, (schedule A i).level := by
    apply sum_subset (Icc_subset_Icc (le_refl _) (by unfold n;omega))
    intro j hj he'
    exact (terminal A (j:=j) (by
      have := mem_Icc.mp hj
      rw [mem_Icc] at he'
      omega)).1
  rw [hs,loss,←add_assoc]
  exact he

/-- Uniform alternating prolongation bound. The error term is independent
of the field size and both input ranks. Take Hᵢ to be the support function
of the points (dim P, dim slice(A,P)) in direction (−i,1). -/
theorem tableau_bound [Finite K] (h : Compatible A B) (H : ℕ → ℕ)
    (hH : ∀ i ∈ Icc 1 (finrank K A), ∀ P : Submodule K X,
      finrank K (slice A P) ≤ H i + i * finrank K P) :
    finrank K B ≤ (∑ i ∈ Icc 1 (finrank K A), H i) + loss (finrank K X) := by
  cases subsingleton_or_nontrivial X with
  | inl hX => simp
  | inr hX =>
    haveI : Finite X := Module.finite_of_finite K
    haveI : Finite V := Module.finite_of_finite K
    letI := Fintype.ofFinite K
    letI := Fintype.ofFinite V
    letI : Finite (Submodule K X) := Finite.of_injective (fun P : Submodule K X => (P : Set X)) SetLike.coe_injective
    letI := Fintype.ofFinite (Submodule K X)
    apply (scheduled_bound h).trans
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro i hi
    have hs := (schedule A i).level_eq
    change ((schedule A i).level : ℤ) = (finrank K (slice A (schedule A i).first):ℤ) - (i:ℤ) * (finrank K (schedule A i).first : ℤ) at hs
    have ht := hH i hi (schedule A i).first
    omega


end BilinearMoments
end

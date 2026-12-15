import BilinearExplosion.Live
import Mathlib.LinearAlgebra.Determinant

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

variable {T : Type} [AddCommGroup T]

lemma depth_sum (S : Finset ι) (f : ι → T → K)
    (h : ∀ i, Depth d (f i)) : Depth d (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simp; exact depth_const _ _
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

lemma depth_prod (S : Finset ι) (v : ι → ℕ) (f : ι → T → K) (h : ∀ i, Depth (v i) (f i)) :
    Depth (∑ i ∈ S, v i) (fun x => ∏ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simp; exact depth_const _ _
  | @insert i S hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact (h i).mul ih

lemma depth_det (A : T → (Fin n → K) →ₗ[K] (Fin n → K))
    (h : ∀ x y, A (x+y) = A x + A y) : Depth n (fun x => (A x).det) := by
  simp_rw [←LinearMap.det_toMatrix', Matrix.det_apply']
  apply depth_sum
  intro σ
  have hf (i : Fin n) : Depth 1 (fun x => LinearMap.toMatrix' (A x) (σ i) i) := by
    rw [Depth]
    intro u
    rw [Depth]
    intro x y
    simp [shift,h]
  have hp := depth_prod univ (fun _ : Fin n => 1) _ hf
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hp
  have hk := (depth_const ((Equiv.Perm.sign σ : ℤ) : K) 0).mul hp
  rw [zero_add] at hk
  exact hk

end BilinearExplosion
end

import BilinearBulk.SharedRows

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [FiniteDimensional K V] [FiniteDimensional K X]
variable [Fintype ι] {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)]

/-- Rectangle bound via a simultaneous peak and restriction on complements.
There is no lower bound on the size of the field. -/
theorem rect_peak (f : ∀ i, X →ₗ[K] (V →ₗ[K] W i))
    (hin : ∀ i, Injective (f i)) (hw : ∀ i, finrank K (W i) ≤ r)
    (hm : ∀ y, 2*(∑ i, finrank K (LinearMap.range (f i y))) ≤ r) :
    2*Fintype.card ι*finrank K X ≤
      finrank K V*r + 2*Fintype.card ι*(Fintype.card ι * (r*r)) := by
  obtain ⟨x,hx⟩ := bounded_peak (n:=r)
    (fun y => ∑ i, finrank K (LinearMap.range (f i y)))
    (by intro y;have h := hm y;dsimp;omega)
  choose D hD using fun i => (LinearMap.ker (f i x)).exists_isCompl
  have hc : finrank K X ≤ Fintype.card ι * (r*r) +
      finrank K (LinearMap.ker (observe f D)) := by
    apply bundle
    intro i
    rw [Module.finrank_linearMap,complement_dim _ _ (hD i)]
    exact Nat.mul_le_mul ((LinearMap.range (f i x)).finrank_le.trans (hw i)) (hw i)
  have he := sum_le_sum (s:=univ) fun i _ => stable_cost f x D hD hx i (hin i)
  rw [sum_const,card_univ,smul_eq_mul,← Finset.mul_sum] at he
  have ha := Nat.mul_le_mul_left (finrank K V) (hm x)
  have hb := Nat.mul_le_mul_left (2*Fintype.card ι) hc
  nlinarith only [ha,hb,he]


end BilinearBulk
end

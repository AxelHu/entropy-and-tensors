import BilinearMoments.Couple
import BilinearMoments.Trace

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

namespace Chart
variable [Fintype ι]

variable (D : Chart K V X ι)
  {Y Z : Type} [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
variable (k : ι) (J : Y →ₗ[K] V) (H : Z →ₗ[K] V)

variable {U : Type} [AddCommGroup U] [Module K U] (R : U →ₗ[K] V)

omit [Fintype ι] in
lemma independent_rows (hR : ∀ i v, R v ∈ D.P i)
    (hc : ∀ u x, R u = D.L x → u = 0)
    (hs : ∀ v, (∀ j, v ∈ D.P j ∧ D.g j v = 0) → v = 0) :
    Injective (D.commonRows R) := by
  intro a b he
  apply sub_eq_zero.mp
  apply hc _ (D.g none (R (a-b)))
  apply sub_eq_zero.mp
  apply hs
  intro j
  refine ⟨(D.P j).sub_mem (hR j _) (D.common j _),?_⟩
  rw [map_sub,D.retract]
  cases j with
  | none => exact sub_self _
  | some i =>
    have hz : D.commonRows R (a-b) = 0 := by rw [map_sub,he,sub_self]
    exact congrFun hz i

/-- R parametrizes the shared residual dual block; J,H probe the
private coordinates at the eliminated vertex and vertex k. When
two graph differences have large rank the off-diagonal block gives
a separate quadratic loss, in addition to all shared row costs. -/
theorem block_cost [FiniteDimensional K X] [FiniteDimensional K U] (i : ι)
    (hR : ∀ j v, R v ∈ D.P j)
    (hc : ∀ u x, R u = D.L x → u = 0)
    (hs : ∀ v, (∀ j, v ∈ D.P j ∧ D.g j v = 0) → v = 0)
    (hJ : ∀ j y, J y ∈ D.P (some j))
    (hH : ∀ j, j ≠ some k → ∀ z, H z ∈ D.P j)
    (hf : Fintype.card ι * finrank K U + r ≤ finrank K (D.edge (some i) (some k) J).range)
    (hg : Fintype.card ι * finrank K U + r ≤ finrank K (D.edge (some i) none H).range) :
    finrank K D.rel + finrank K U * (finrank K X - Fintype.card ι * finrank K U) + r.choose 2 ≤
      Fintype.card ι * (finrank K X).choose 2 := by
  rw [←D.trace_rank]
  exact joint_cost _ i _ _ _ (D.independent_rows R hR hc hs) (D.single_visible k J H i)
    hf hg _ (D.on_rows R hR) (D.on_cross k J H hJ hH)

end Chart

end BilinearMoments
end
